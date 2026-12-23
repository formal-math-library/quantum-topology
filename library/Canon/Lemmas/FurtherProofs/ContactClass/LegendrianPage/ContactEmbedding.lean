/-
Closed contact three-manifolds as contact submanifolds of Euclidean spaces.
-/
import Canon.Lemmas.ContactOpenBook.Ambient
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Manifold3.Contact

/-!
# Embedding a contact manifold

A closed contact three-manifold is the carrier of a contact submanifold of a Euclidean space, with
the form extended by a retraction.

## Main results

* `FurtherProofs.ContactClass.IsContactEmbedding`: the embedding carries the form to that of the
  submanifold.
* `FurtherProofs.ContactClass.exists_isContactEmbedding`: there is such an embedding.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module ContactOpenBook

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The differential of a map to a Euclidean space. -/
def spaceDeriv {N : ℕ} (ι : M → Space N) (x : M) : TangentSpace (𝓡 3) x →L[ℝ] Space N :=
  mfderiv (𝓡 3) (𝓡 N) ι x

variable [IsManifold (𝓡 3) ∞ M]

/-- The map `ι` embeds the manifold as the carrier of `A`, with the retraction `r`, and carries the
form `α` to that of `A`. -/
structure IsContactEmbedding {N : ℕ} (A : Ambient N)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (ι : M → Space N) (r : Space N → M) :
    Prop where
  /-- The embedding is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡 N) ∞ ι
  /-- The retraction is smooth. -/
  contMDiffOn : ContMDiffOn (𝓡 N) (𝓡 3) ∞ r A.dom
  /-- They give the projection to the manifold. -/
  Φ_eq : ∀ y, A.Φ y = ι (r y)
  /-- The image. -/
  range_eq : range ι = A.carrier
  /-- The retraction is a left inverse. -/
  leftInverse : LeftInverse r ι
  /-- The differential is injective. -/
  injective : ∀ x, Injective (spaceDeriv ι x)
  /-- It maps to the tangent space. -/
  T_apply : ∀ x v, A.T (ι x) (spaceDeriv ι x v) = spaceDeriv ι x v
  /-- It maps onto the tangent space. -/
  exists_eq : ∀ x v, ∃ u, spaceDeriv ι x u = A.T (ι x) v
  /-- The form. -/
  a_apply : ∀ x v, A.a (ι x) (spaceDeriv ι x v) = α x ![v]
  /-- Its differential. -/
  form_apply : ∀ x u v, A.form (ι x) (spaceDeriv ι x u) (spaceDeriv ι x v) =
    Manifold.extDeriv (𝓡 3) α x ![u, v]

variable [T2Space M] [CompactSpace M] [Nonempty M]

/-- **Embedding a contact manifold.** -/
theorem exists_isContactEmbedding {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : Manifold3.IsContactForm o α) :
    ∃ (N : ℕ) (A : Ambient N) (ι : M → Space N) (r : Space N → M), IsContactEmbedding A α ι r := by
  obtain ⟨N, ι, U, r, hι, hU, hr, hmem, hinv⟩ := Manifold.exists_smooth_retraction (n := 3) (M := M)
  have hrev : ∀ y ∈ U, ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 N) (𝓡 3) ∞ r z := fun y hy =>
    eventually_of_mem (hU.mem_nhds hy) fun z hz => hr.contMDiffAt (hU.mem_nhds hz)
  let dr : ∀ x : M, Space N →L[ℝ] TangentSpace (𝓡 3) x := fun x => mfderiv (𝓡 N) (𝓡 3) r (ι x)
  have hrd : ∀ x, MDifferentiableAt (𝓡 N) (𝓡 3) r (ι x) := fun x =>
    (hr.contMDiffAt (hU.mem_nhds (hmem x))).mdifferentiableAt (by simp)
  have hιd : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 N) ι x := fun x => (hι x).mdifferentiableAt (by simp)
  have hdd : ∀ x v, dr x (spaceDeriv ι x v) = v := fun x v => by
    show mfderiv (𝓡 N) (𝓡 3) r (ι x) (mfderiv (𝓡 3) (𝓡 N) ι x v) = v
    refine (mfderiv_comp_apply x (hrd x) (hιd x) v).symm.trans ?_
    rw [show r ∘ ι = id from funext hinv, mfderiv_id]
    rfl
  have hTd : ∀ x v, fderiv ℝ (ι ∘ r) (ι x) v = spaceDeriv ι x (dr x v) := fun x v => by
    rw [← mfderiv_eq_fderiv]
    refine (mfderiv_comp_apply (ι x) (hιd _) (hrd x) v).trans ?_
    rw [hinv]
    rfl
  -- the form
  let η : Space N → Space N [⋀^Fin 1]→L[ℝ] ℝ := Manifold.pullback (𝓡 N) (𝓡 3) r α
  have hη : ∀ y ∈ U, ContDiffAt ℝ ∞ η y := fun y hy => by
    have h := Manifold.contDiffWithinAt_formInChart_pullback (I := 𝓡 N) (I' := 𝓡 3) (hrev y hy)
      (hα.1.contDiffWithinAt (r y))
    rw [Manifold.formInChart_modelSpace] at h
    simp [chartAt_self_eq] at h
    exact h.contDiffAt univ_mem
  let a : Space N → Space N →L[ℝ] ℝ := fun y =>
    (ContinuousAlternatingMap.ofSubsingleton ℝ (Space N) ℝ (0 : Fin 1)).symm (η y)
  have hav : ∀ y v, a y v = η y ![v] := fun y v =>
    congrArg (η y) (funext fun k => by fin_cases k; rfl)
  have ha : ContDiffOn ℝ ∞ a U := fun y hy =>
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Space N) (F := ℝ)
      (0 : Fin 1)).symm.contDiff.contDiffAt.comp y (hη y hy)).contDiffWithinAt
  have ha1 : ∀ x v, a (ι x) (spaceDeriv ι x v) = α x ![v] := fun x v => by
    rw [hav]
    refine (Manifold.pullback_apply (I := 𝓡 N) (I' := 𝓡 3) r α (ι x) _).trans ?_
    rw [show (fun i => mfderiv (𝓡 N) (𝓡 3) r (ι x) (![spaceDeriv ι x v] i)) = ![v] by
      funext i; fin_cases i; exact hdd x v]
    exact congrArg (fun z => α z ![v]) (hinv x)
  have hda : ∀ x u v, fderiv ℝ a (ι x) (spaceDeriv ι x u) (spaceDeriv ι x v) -
      fderiv ℝ a (ι x) (spaceDeriv ι x v) (spaceDeriv ι x u) =
        Manifold.extDeriv (𝓡 3) α x ![u, v] := fun x u v => by
    have hd : DifferentiableAt ℝ a (ι x) :=
      ((ha _ (hmem x)).contDiffAt (hU.mem_nhds (hmem x))).differentiableAt (by simp)
    have he : ∀ p q, fderiv ℝ a (ι x) p q = fderiv ℝ (fun z => η z ![q]) (ι x) p := fun p q => by
      rw [show (fun z => η z ![q]) = fun z => a z q from funext fun z => (hav z q).symm,
        fderiv_clm_apply hd (differentiableAt_const q), fderiv_fun_const]
      simp
    have h1 := extDeriv_apply ((hη _ (hmem x)).differentiableAt (by simp))
      ![spaceDeriv ι x u, spaceDeriv ι x v]
    rw [Fin.sum_univ_two] at h1
    have h2 : _root_.extDeriv η (ι x) ![spaceDeriv ι x u, spaceDeriv ι x v] =
        Manifold.pullback (𝓡 N) (𝓡 3) r (Manifold.extDeriv (𝓡 3) α) (ι x)
          ![spaceDeriv ι x u, spaceDeriv ι x v] := by
      rw [← Manifold.extDeriv_self η]
      exact congrArg (fun L : Space N [⋀^Fin 2]→L[ℝ] ℝ => L ![spaceDeriv ι x u, spaceDeriv ι x v])
        (Manifold.extDeriv_pullback_apply (hrev _ (hmem x))
          (hα.1.differentiableWithinAt (r (ι x))))
    have h3 : Manifold.pullback (𝓡 N) (𝓡 3) r (Manifold.extDeriv (𝓡 3) α) (ι x)
        ![spaceDeriv ι x u, spaceDeriv ι x v] = Manifold.extDeriv (𝓡 3) α x ![u, v] := by
      refine (Manifold.pullback_apply (I := 𝓡 N) (I' := 𝓡 3) r _ (ι x) _).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => Manifold.extDeriv (𝓡 3) α z ![u, v]) (hinv x))
      refine congrArg (Manifold.extDeriv (𝓡 3) α (r (ι x))) ?_
      funext i
      fin_cases i
      · exact hdd x u
      · exact hdd x v
    rw [h2.trans h3] at h1
    rw [h1, he, he, show (0 : Fin 2).removeNth ![spaceDeriv ι x u, spaceDeriv ι x v] =
        ![spaceDeriv ι x v] by funext i; fin_cases i; rfl,
      show (1 : Fin 2).removeNth ![spaceDeriv ι x u, spaceDeriv ι x v] = ![spaceDeriv ι x u] by
        funext i; fin_cases i; rfl]
    simp
    ring
  have hN : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨finCongr finrank_euclideanSpace_fin.symm 0⟩
  let A : Ambient N :=
    { carrier := range ι
      dom := U
      Φ := ι ∘ r
      a := a
      isCompact := isCompact_range hι.continuous
      nonempty := range_nonempty ι
      isOpen_dom := hU
      subset_dom := range_subset_iff.2 hmem
      contDiffOn_Φ := contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn hr)
      contDiffOn_a := ha
      mapsTo_Φ := fun y _ => mem_range_self _
      Φ_eq := by rintro _ ⟨x, rfl⟩; exact congrArg ι (hinv x)
      contact := by
        rintro _ ⟨x, rfl⟩
        let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x) :=
          Basis.adjustToOrientation
            (finBasis ℝ (EuclideanSpace ℝ (Fin 3)) : Basis _ ℝ (TangentSpace (𝓡 3) x)) (o.toFun x)
        let e : Fin 3 → TangentSpace (𝓡 3) x :=
          fun k => b (finCongr finrank_euclideanSpace_fin.symm k)
        refine ⟨fun k => spaceDeriv ι x (e k), fun k => by rw [hTd, hdd], fun u => ?_, ?_⟩
        · rw [hTd, Submodule.mem_span_range_iff_exists_fun]
          refine ⟨fun k => b.repr (dr x u) (finCongr finrank_euclideanSpace_fin.symm k), ?_⟩
          conv_rhs => rw [← b.sum_repr (dr x u)]
          rw [← Equiv.sum_comp (finCongr finrank_euclideanSpace_fin.symm), map_sum]
          exact Finset.sum_congr rfl fun k _ => (map_smul _ _ _).symm
        · have h2 := hα.2 x b (Basis.orientation_adjustToOrientation _ _)
          rw [show (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) =
              ![e 0, e 1, e 2] by funext i; fin_cases i <;> rfl, Manifold.wedgeOne_apply_two] at h2
          simp only [ha1, hda]
          exact h2.ne' }
  exact ⟨N, A, ι, r, hι, hr, fun _ => rfl, rfl, hinv, fun x => LeftInverse.injective (hdd x),
    fun x v => (hTd x _).trans (congrArg _ (hdd x v)), fun x v => ⟨dr x v, (hTd x v).symm⟩, ha1,
    hda⟩

end FurtherProofs.ContactClass
