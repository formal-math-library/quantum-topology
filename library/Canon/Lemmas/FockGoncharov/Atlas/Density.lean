/-
Generic framed local systems are dense.
-/
import Canon.Lemmas.Analysis.SmallSetAvoidance
import Canon.Lemmas.FockGoncharov.Atlas.GenericApproximation
import Canon.Lemmas.FockGoncharov.Atlas.LimitSystem
import Canon.Lemmas.FockGoncharov.Atlas.SmallStrata

/-!
# Density of the generic framed local systems

A framed local system over `ℂ` is a zero of the gluing equations.  The zeros with some pair of
flags of a side not opposite lie in the image of spaces of smaller dimension, so near every zero
there are zeros with all pairs opposite, and near these there are configurations with all triples
generic.

## Main statement

* `FockGoncharov.exists_isLimit_hasCoordinates`: every system is a limit of systems with
  coordinates.
-/

open Surface Filter Topology Matrix
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u

variable {m : ℕ} {F E : Type*}

/-- The matrices at the corners and on the edges of a configuration. -/
def configurationMatrices (g₀ : F × Fin 3 → GL (Fin m) ℂ) (z : GluingData F E m) :
    (F × Fin 3 → Matrix (Fin m) (Fin m) ℂ) × (E → Matrix (Fin m) (Fin m) ℂ) :=
  (cornerFrame g₀ z, edgeValue z)

/-- The generic glued configurations. -/
def genericConfigurations (σ τ : E → F × Fin 3) :
    Set ((F × Fin 3 → Matrix (Fin m) (Fin m) ℂ) × (E → Matrix (Fin m) (Fin m) ℂ)) :=
  {w | ∃ (g : F × Fin 3 → GL (Fin m) ℂ) (a : E → GL (Fin m) ℂ),
    (fun q => (g q : Matrix (Fin m) (Fin m) ℂ)) = w.1 ∧
    (fun e => (a e : Matrix (Fin m) (Fin m) ℂ)) = w.2 ∧
    (∀ f, IsGenericTriple fun i => (g (f, i) : Flag ℂ m)) ∧
    ∀ e, ProjGenLinGroup.mk (a e) • (g (σ e) : Flag ℂ m) = g (nextCorner (τ e)) ∧
      ProjGenLinGroup.mk (a e) • (g (nextCorner (σ e)) : Flag ℂ m) = g (τ e)}

/-- **Every glued configuration is a limit of generic ones.** -/
theorem mem_closure_genericConfigurations [Fintype F] [Fintype E] {σ τ : E → F × Fin 3}
    (hbij : Function.Bijective (Sum.elim σ τ)) (g₀ : F × Fin 3 → GL (Fin m) ℂ)
    {z₀ : GluingData F E m} (hz₀ : z₀ ∈ edgeDomain F E m) (h0 : gluingMap g₀ σ τ z₀ = 0) :
    configurationMatrices g₀ z₀ ∈ closure (genericConfigurations σ τ) := by
  obtain ⟨I, hI, d, s, φ, hs, hφ, hdim, hcover⟩ := exists_small_charts g₀ σ τ hbij
  have hO : IsOpen (edgeDomain F E m) := by
    simp only [edgeDomain, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun e => ?_
    exact isOpen_ne.preimage (Continuous.matrix_det
      (continuous_matrix fun i j => by simp only [edgeValue, Matrix.of_apply]; fun_prop))
  have hcl : z₀ ∈ closure ({z ∈ edgeDomain F E m | gluingMap g₀ σ τ z = 0} \
      {z | z ∈ edgeDomain F E m ∧ gluingMap g₀ σ τ z = 0 ∧
        ∃ q, ¬IsOppositePair (cornerFrame g₀ z q) (cornerFrame g₀ z (nextCorner q))}) :=
    IsolatedZero.mem_closure_zeros_diff hO hz₀ (contDiff_gluingMap g₀ σ τ).contDiffOn h0 hs hφ
      hcover fun i => by simpa using hdim i
  have hcont : Continuous (configurationMatrices (E := E) g₀) :=
    (continuous_pi fun q => continuous_matrix fun i j =>
      (contDiff_cornerFrame g₀ q i j).continuous).prodMk
      (continuous_pi fun e => continuous_matrix fun i j => by
        simp only [edgeValue, Matrix.of_apply]
        fun_prop)
  refine closure_minimal ?_ isClosed_closure
    (image_closure_subset_closure_image hcont ⟨z₀, hcl, rfl⟩)
  rintro _ ⟨z, ⟨⟨hz, hz0⟩, hgood⟩, rfl⟩
  obtain ⟨g, a, hgen, hglue, hg, ha⟩ := exists_generic_approximation hz hz0 fun q => by
    by_contra h
    exact hgood ⟨hz, hz0, q, h⟩
  exact mem_closure_of_tendsto
    (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 hg) (tendsto_pi_nhds.2 ha))
    (Eventually.of_forall fun n => ⟨g n, a n, rfl, rfl, hgen n, hglue n⟩)

variable {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M] {P : Finset M}
  {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} {σ : E → F × Fin 3}

/-- **The generic systems are dense**: every system is a limit of systems with coordinates. -/
theorem exists_isLimit_hasCoordinates (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e)
    (hmate : ∀ q, ∃ q', T.IsMate q q') (L : FramedLocalSystem ℂ m P) :
    ∃ Lseq : ℕ → FramedLocalSystem ℂ m P,
      FramedLocalSystem.IsLimit Lseq L ∧ ∀ k, ∃ x, HasCoordinates T σ (Lseq k) x := by
  classical
  have := T.finite_faces
  have := T.finite_edges
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite E
  have hmate₀ := hmate
  choose mate hmate using hmate
  set τ : E → F × Fin 3 := fun e => mate (σ e)
  have hside : ∀ e, T.side (τ e).1 (τ e).2 = e := fun e => (hmate (σ e)).2.symm.trans (hσ e)
  have hbij : Function.Bijective (Sum.elim σ τ) := by
    refine ⟨Function.Injective.sumElim (fun e e' h => by rw [← hσ e, h, hσ])
      (fun e e' h => by rw [← hside e, h, hside]) fun e e' h => ?_, fun q => ?_⟩
    · obtain rfl : e = e' := by rw [← hσ e, h, hside]
      exact (hmate (σ e)).1 h
    · rcases IdealTriangulation.eq_or_eq_of_isMate hσ (hmate q) with h | h
      · exact ⟨.inl _, h.symm⟩
      · refine ⟨.inr (T.side (mate q).1 (mate q).2), ?_⟩
        show mate (σ (T.side (mate q).1 (mate q).2)) = q
        rw [← h]
        exact (hmate (mate q)).unique (hmate q).symm
  choose G₀ hG₀ using fun f i => exists_isCornerFlag T L f i triangleCentre
  choose g₀ hg₀ using fun q : F × Fin 3 => QuotientGroup.mk_surjective (G₀ q.1 q.2)
  choose a₀ ha₀ using fun e => ProjGenLinGroup.mk_surjective (centreCrossing T L (σ e) (τ e))
  let z₀ : GluingData F E m := (0, fun e => (a₀ e : Matrix (Fin m) (Fin m) ℂ))
  have hframe : ∀ q, cornerFrame g₀ z₀ q = g₀ q := fun q => by
    have e : cellMatrix (Fin.revPerm : Equiv.Perm (Fin m)) (z₀.1 q) =
        (1 : Matrix (Fin m) (Fin m) ℂ) := by
      ext i j
      rw [cellMatrix_apply, Matrix.one_apply]
      split_ifs with h h' <;> first | rfl | exact absurd h' (ne_of_gt (mem_inversionSet.1 h).1)
    rw [cornerFrame, e, mul_one]
  have hz₀ : z₀ ∈ edgeDomain F E m := fun e =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (a₀ e).isUnit).ne_zero
  have hzero : gluingMap g₀ σ τ z₀ = 0 := by
    funext p r
    have h1 := centreCrossing_smul hG₀ (hmate (σ p.1))
    have h2 := centreCrossing_smul_add_one hG₀ (hmate (σ p.1))
    rw [← ha₀, ← hg₀ (σ p.1), ← hg₀ ((mate (σ p.1)).1, (mate (σ p.1)).2 + 1),
      smul_flag_eq_iff] at h1
    rw [← ha₀, ← hg₀ ((σ p.1).1, (σ p.1).2 + 1), ← hg₀ (mate (σ p.1)), smul_flag_eq_iff] at h2
    simp only [gluingMap, hframe, nextCorner]
    split_ifs
    · exact h1 _ _ (mem_inversionSet.1 r.2).1
    · exact h2 _ _ (mem_inversionSet.1 r.2).1
  have : FirstCountableTopology (Matrix (Fin m) (Fin m) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin m → Fin m → ℂ))
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.1
    (mem_closure_genericConfigurations hbij g₀ hz₀ hzero)
  choose g a hg ha hgen hglue using hw
  let J : ℕ → E → PGL(m, ℂ) := fun n e => ProjGenLinGroup.mk (a n e)
  let G : ℕ → F → Fin 3 → Flag ℂ m := fun n f i => g n (f, i)
  have hJ₀ : ∀ e q', T.IsMate (σ e) q' →
      centreCrossing T L (σ e) (τ e) = centreCrossing T L (σ e) q' := fun e q' h => by
    rw [show τ e = q' from (hmate (σ e)).unique h]
  have hJ : ∀ n, IsGluedFlags T (T.edgeCrossing σ (J n)) (G n) := fun n =>
    isGluedFlags_edgeCrossing hσ fun e g' l h => by
      have h' := hglue n e
      rw [show τ e = (g', l) from (hmate (σ e)).unique h] at h'
      exact h'
  have hgl : ∀ q, Tendsto (fun n => g n q) atTop (𝓝 (g₀ q)) := fun q =>
    tendsto_units_of_tendsto_val (by
      have h1 := tendsto_pi_nhds.1 hlim.fst_nhds q
      simp only [← hg, configurationMatrices, hframe] at h1
      exact h1)
  have hal : ∀ e, Tendsto (fun n => a n e) atTop (𝓝 (a₀ e)) := fun e =>
    tendsto_units_of_tendsto_val (by
      have h1 := tendsto_pi_nhds.1 hlim.snd_nhds e
      simp only [← ha] at h1
      exact h1)
  refine ⟨_, isLimit_gluedSystem (J := J) (G := G) hσ hG₀ hJ₀ (fun e => ?_) (fun f i => ?_) hJ,
    fun n => exists_hasCoordinates_gluedSystem hσ hmate₀ _ _ (fun f => ?_) (hgen n)⟩
  · rw [show quotClass (centreCrossing T L (σ e) (τ e)) =
      (QuotientGroup.mk (a₀ e) : GL (Fin m) ℂ ⧸ Subgroup.center (GL (Fin m) ℂ)) from
        congrArg quotClass (ha₀ e).symm]
    exact (QuotientGroup.continuous_mk.tendsto _).comp (hal e)
  · rw [← hg₀ (f, i)]
    exact (QuotientGroup.continuous_mk.tendsto _).comp (hgl (f, i))
  · rw [IdealTriangulation.edgeGauge_of_pos fun i => by norm_num [triangleCentre],
      T.faceClass_self, classTransport_refl]

end FockGoncharov
