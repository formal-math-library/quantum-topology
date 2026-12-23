/-
Moves of closed 3-manifolds keep the top summand of instanton homology.
-/
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Algebra
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Finite
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Additive

/-!
# The top summand under moves

By the laws of instanton homology the moves of marked manifolds keep the dimensions of the summands:
another surface in the same manifold gives the same eigenspaces, and by excision a crosswise gluing
with a surface bundle, or along a torus, is a tensor product with a line.

## Main results

* `InstantonKnot.IsAdditive.eq_of_sameClassOn`: homotopic maps to the circle.
* `InstantonKnot.IsNull.maxGenEigenspace_le`: tori on which the bundle is odd.
* `InstantonKnot.Marked.IsMultiple.hasSameSummands`,
  `InstantonKnot.Marked.IsBundleSum.hasSameSummands`,
  `InstantonKnot.Marked.IsTorusSum.hasSameSummands`: the moves.
* `InstantonKnot.Marked.Joined.hasSameSummands`: chains of moves.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Module InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

section CircleMaps

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {E E' : N → ℂ}
  {A : Type*} [AddCommGroup A] {K : (N → ℂ) → A}

/-- A homomorphism takes the same value on homotopic maps to the circle. -/
theorem IsAdditive.eq_of_sameClassOn (hK : IsAdditive K) (hE : IsCircleMap E)
    (hE' : IsCircleMap E') (h : SameClassOn univ E E') : K E' = K E := by
  obtain ⟨f, hf, he⟩ := h
  rw [continuousOn_univ] at hf
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := fun x => by
    have hg := (hE'.mul hE.star).mul (.exp (f := fun _ => -f x) contMDiff_const)
    have he' : ∀ y, E' y * conj (E y) * Complex.exp ((-f x : ℝ) * Complex.I) =
        Circle.exp (f y - f x) := fun y => by
      have h1 : E y * conj (E y) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hE.norm_eq_one, one_pow,
          Complex.ofReal_one]
      rw [he y (mem_univ y), Circle.coe_exp, sub_eq_add_neg, Complex.ofReal_add, add_mul,
        Complex.exp_add]
      linear_combination Complex.exp (f y * Complex.I) * Complex.exp ((-f x : ℝ) * Complex.I) * h1
    refine ContMDiffAt.congr_of_eventuallyEq (f := fun y => Complex.arg
      (E' y * conj (E y) * Complex.exp ((-f x : ℝ) * Complex.I)) + f x) ?_ ?_
    · refine ContMDiffAt.add ((Manifold.contDiffAt_arg ?_).contMDiffAt.comp x
        hg.contMDiff.contMDiffAt) contMDiffAt_const
      rw [he', sub_self, Circle.exp_zero]
      exact Complex.one_mem_slitPlane
    · filter_upwards [hf.continuousAt (Ioc_mem_nhds (sub_lt_self (f x) Real.pi_pos)
        (lt_add_of_pos_right (f x) Real.pi_pos))] with y hy
      rw [he', Circle.arg_exp (by linarith [hy.1]) (by linarith [hy.2]), sub_add_cancel]
  rw [show E' = fun x => E x * Complex.exp (f x * Complex.I) from funext fun x => he x (mem_univ x),
    hK.mul hE (.exp hs), hK.exp hs, add_zero]

end CircleMaps

/-- An operator has one eigenvalue on an invariant subspace if the other generalised eigenspaces do
not meet it. -/
private theorem le_maxGenEigenspace {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {T : End ℂ V} {S : Submodule ℂ V} (hS : ∀ x ∈ S, T x ∈ S) {z₀ : ℂ}
    (h : ∀ z, End.maxGenEigenspace T z ⊓ S ≠ ⊥ → z = z₀) : S ≤ End.maxGenEigenspace T z₀ := by
  rw [Submodule.eq_iSup_inf_genEigenspace ⊤ hS (End.iSup_maxGenEigenspace_eq_top T)]
  refine iSup_le fun z => ?_
  by_cases hz : z = z₀
  · exact hz ▸ inf_le_right
  · have := not_not.1 (mt (h z) hz)
    rw [inf_comm] at this
    exact this.le.trans bot_le

/-- The surface and a torus have the eigenspaces of the surface. -/
private theorem maxGenEigenspace_add_inf {V : Type*} [AddCommGroup V] [Module ℂ V] {R T Q : End ℂ V}
    (h : Commute R T) (hT : End.maxGenEigenspace Q 2 ≤ End.maxGenEigenspace T 0) (z : ℂ) :
    End.maxGenEigenspace (R + T) z ⊓ End.maxGenEigenspace Q 2 =
      End.maxGenEigenspace R z ⊓ End.maxGenEigenspace Q 2 := by
  ext x
  refine and_congr_left fun hQ => ⟨fun hx => ?_, fun hx => ?_⟩
  · have h1 := mem_maxGenEigenspace_add ((h.add_left (.refl T)).smul_right (-1 : ℂ)) hx
      (mem_maxGenEigenspace_smul (-1) (hT hQ))
    rwa [neg_one_smul, add_neg_cancel_right, mul_zero, add_zero] at h1
  · have h1 := mem_maxGenEigenspace_add h hx (hT hQ)
    rwa [add_zero] at h1

/-- An equivalence carries the summands along. -/
private theorem finrank_summand_eq_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] {G : GradedOperators V}
    {G' : GradedOperators W} {e : V ≃ₗ[ℂ] W} {s : ZMod 2} (he : G.IsHom G' e.toLinearMap s)
    (g i : ℤ) (q : ZMod 2) : finrank ℂ ↥(G.summand g i ⊓ G.part q) =
      finrank ℂ ↥(G'.summand g i ⊓ G'.part (q + s)) := by
  have h := map_inf_eq_of_exact (G.isGradedBy_summand (g := g) i) (G'.isGradedBy_summand i) he.mem
    (he.map_summand (b := (0 : W →ₗ[ℂ] V)) (by rw [LinearEquiv.range, LinearMap.ker_zero]) i) q
  rw [LinearMap.ker_zero, top_inf_eq] at h
  rw [← h]
  exact (e.finrank_map_eq _).symm

namespace Marked

attribute [local instance] finiteDimensional_homology

variable (L : Laws) {A B : Marked}

theorem isCircleMap_surface (A : Marked) : IsCircleMap A.surface :=
  ⟨A.contMDiff_surface, A.norm_surface⟩

theorem isCircleMap_grading (A : Marked) : IsCircleMap A.grading :=
  ⟨A.contMDiff_grading, A.norm_grading⟩

/-- A surface is one copy of itself. -/
private theorem isMultiple_self (A : Marked) : A.IsMultiple A := by
  refine ⟨.refl _ _ _, 1, fun _ => -1, .id _, ?_, one_pos, ⟨⟨contMDiff_const, by simp⟩, .inl ?_⟩,
    by simp, ⟨fun _ => Real.pi, continuousOn_const, fun y _ => ?_⟩,
    ⟨fun _ => 0, continuousOn_const, fun y _ => ?_⟩⟩
  · refine ⟨fun _ _ => 1, fun z _ => ⟨univ, Filter.univ_mem, by simp⟩, fun z hz => ?_⟩
    simp at hz
  · exact fun _ => by norm_num
  · simp
  · simp

include L

/-- The operator of a torus on which the bundle is odd is nilpotent for the eigenvalue `2` of the
point. -/
theorem _root_.FurtherProofs.InstantonKnot.IsNull.maxGenEigenspace_le {τ : A.Y → ℂ}
    (h : IsNull A.curve τ) {a : FloerData A.orientation A.curve} (d : OrientationData a) :
    End.maxGenEigenspace d.muPoint 2 ≤ End.maxGenEigenspace (d.muOfMap τ) 0 := by
  obtain hτ | hτ := h.ne_one_or
  · have h0 : d.muOfMap τ = 0 := by
      rw [(L.isAdditive_mu d).congr (E := fun _ => Complex.exp ((Real.pi : ℝ) * Complex.I))
        (.exp contMDiff_const) h.toIsCircleMap (fun y hy => (hτ y hy).elim) fun y hy => by
          rw [Complex.exp_pi_mul_I] at hy
          norm_num at hy]
      exact (L.isAdditive_mu d).exp contMDiff_const
    rw [h0]
    intro x _
    exact (End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp⟩
  · refine le_maxGenEigenspace (End.mapsTo_maxGenEigenspace_of_comm
      (L.commute_muPoint d h.toIsCircleMap).symm 2) fun z hz => ?_
    obtain ⟨k, hk, rfl⟩ := L.exists_eq_two_mul hτ d hz
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk)
    rw [Int.cast_zero, mul_zero]

/-- The operators of a marked manifold, with another surface. -/
private def withSurface {a : FloerData A.orientation A.curve} (d : OrientationData a)
    {ε : a.CriticalClass → ZMod 2} (hε : d.IsParity ε) {θ : A.Y → ℂ} (hθ : IsCircleMap θ) :
    GradedOperators d.homology :=
  { operators L d hε with
    surface := d.muOfMap θ
    commute_surface_point := L.commute_muPoint d hθ
    commute_surface_grading := L.commute_mu d hθ A.isCircleMap_grading
    surface_mem := L.mu_mem_parityPart d hε hθ }

/-- **Another surface in the same manifold** has the same top summand. -/
theorem IsMultiple.hasSameSummands (h : A.IsMultiple B) : HasSameSummands A B L := by
  obtain ⟨f, k, τ, hf, hw, hk, hτ, hg, hs, hgr⟩ := h
  intro a d ε hε b d' ε' hε'
  obtain ⟨e, he, hp, hpar⟩ := L.exists_equiv_of_diffeomorph f hf hw d d'
  obtain ⟨s, hs'⟩ := hpar ε ε' hε hε'
  have hmu := L.isAdditive_mu d
  have hB : IsCircleMap (B.surface ∘ f) :=
    ⟨B.contMDiff_surface.comp f.contMDiff, fun y => B.norm_surface (f y)⟩
  have h1 : d.muOfMap (B.surface ∘ f) = (k : ℂ) • d.muOfMap A.surface + d.muOfMap τ := by
    rw [hmu.eq_of_sameClassOn ((A.isCircleMap_surface.pow k).mul hτ.toIsCircleMap) hB hs,
      hmu.mul (A.isCircleMap_surface.pow k) hτ.toIsCircleMap, hmu.pow A.isCircleMap_surface,
      Nat.cast_smul_eq_nsmul]
  have h2 : d.muOfMap (B.grading ∘ f) = d.muOfMap A.grading :=
    hmu.eq_of_sameClassOn A.isCircleMap_grading
      ⟨B.contMDiff_grading.comp f.contMDiff, fun y => B.norm_grading (f y)⟩ hgr
  have hG : (withSurface L d hε hB).IsHom (operators L d' hε') e.toLinearMap s :=
    ⟨hs', he _ B.isCircleMap_surface, hp, fun x => by
      have := he _ B.isCircleMap_grading x
      rwa [h2] at this⟩
  refine ⟨s, fun i q => ?_⟩
  have h3 := topEigenspace_smul_add (L.commute_mu d A.isCircleMap_surface hτ.toIsCircleMap)
    (hτ.maxGenEigenspace_le L d) hk hg
  refine Eq.trans ?_ (finrank_summand_eq_of_equiv hG B.genus i q)
  show finrank ℂ ↥(doubledEigenPart
      (topEigenspace (d.muOfMap A.surface) d.muPoint A.genus) _ i ⊓ _) =
    finrank ℂ ↥(doubledEigenPart
        (topEigenspace (d.muOfMap (B.surface ∘ f)) d.muPoint B.genus) _ i ⊓ _)
  rw [h1, h3]
  rfl

/-- **Gluing with a surface bundle** keeps the top summand. -/
theorem IsBundleSum.hasSameSummands (h : A.IsBundleSum B) : HasSameSummands A B L := by
  obtain ⟨P, P', Q, E, E', hpos, hA, hB, hE', hdA, hdB, hdP, hprod, hfit, hnull⟩ := h
  intro a d ε hε b d' ε' hε'
  obtain ⟨p, ⟨dP⟩⟩ := L.exists_data P
  obtain ⟨εP, hεP⟩ := L.exists_isParity dP
  obtain ⟨p', ⟨dP'⟩⟩ := L.exists_data P'
  obtain ⟨q, ⟨dQ⟩⟩ := L.exists_data Q
  obtain ⟨e, hmu, hbij, hpar⟩ := L.excision E d dP d'
  obtain ⟨s, hs⟩ := hpar _ _ _ hε hεP hε'
  have hline : finrank ℂ ↥(topEigenspace (dP.muOfMap E.dualRight) dP.muPoint E.genus) = 1 := by
    obtain ⟨e', -, hbij', -⟩ := L.excision E' dP dP' dQ
    have := finrank_eq_one_of_bijOn hbij'
      (L.finrank_topEigenspace (hE' ▸ hpos) E'.isOddSurface hprod dQ)
    rwa [hdP, hE'] at this
  rw [hdA, hdB] at hbij
  obtain ⟨s', hs'⟩ := (operators L d hε).exists_finrank_summand_eq
    (withSurface L dP hεP E.isOddSurface_right.toIsCircleMap) (operators L d' hε') (g := E.genus) hs
    (hmu A.isCircleMap_grading P.isCircleMap_grading B.isCircleMap_grading hfit) hbij hline
    (inf_le_right.trans (hnull.maxGenEigenspace_le L dP))
  exact ⟨s', hA ▸ hB ▸ hs'⟩

/-- **Gluing along a torus** keeps the top summand and raises the genus. -/
theorem IsTorusSum.hasSameSummands (h : A.IsTorusSum B) : HasSameSummands A B L := by
  obtain ⟨P, E, S, _, _, _, τ, θ, g, h, hE, hA, hB, hoA, hoP, hprod, hτ, hθ, hτθ, hfs, hfg,
    hnull⟩ := h
  intro a d ε hε b d' ε' hε'
  obtain ⟨p, ⟨dP⟩⟩ := L.exists_data P
  obtain ⟨εP, hεP⟩ := L.exists_isParity dP
  obtain ⟨e, hmu, hbij, hpar⟩ := L.excision E d dP d'
  obtain ⟨s, hs⟩ := hpar _ _ _ hε hεP hε'
  have htop : ∀ {M : Marked} {θ : M.Y → ℂ}, IsOddSurface M.curve θ E.genus →
      ∀ {m : FloerData M.orientation M.curve} (dM : OrientationData m),
      topEigenspace (dM.muOfMap θ) dM.muPoint E.genus = End.maxGenEigenspace dM.muPoint 2 :=
    fun {M θ} hθ m dM => by
      rw [hE] at hθ ⊢
      rw [topEigenspace, Nat.cast_one, Int.cast_one, mul_one, sub_self]
      exact inf_eq_right.2 ((IsNull.mk hθ.toIsCircleMap (.inr hθ)).maxGenEigenspace_le L dM)
  rw [htop E.isOddSurface_left, htop E.isOddSurface_right, htop E.isOddSurface] at hbij
  have hP : ∀ z, End.maxGenEigenspace (dP.muOfMap θ) z ⊓ End.maxGenEigenspace dP.muPoint 2 =
      End.maxGenEigenspace (dP.muOfMap P.surface) z ⊓
          End.maxGenEigenspace dP.muPoint 2 := fun z => by
    rw [(L.isAdditive_mu dP).eq_of_sameClassOn (P.isCircleMap_surface.mul hτ.toIsCircleMap) hθ hτθ,
      (L.isAdditive_mu dP).mul P.isCircleMap_surface hτ.toIsCircleMap]
    exact maxGenEigenspace_add_inf (L.commute_mu dP P.isCircleMap_surface hτ.toIsCircleMap)
      (hτ.maxGenEigenspace_le L dP) z
  obtain ⟨s', hs'⟩ := (operators L d hε).exists_finrank_summand_add_eq (withSurface L dP hεP hθ)
    (operators L d' hε') (g := g) (h := h) hs
    (hmu A.isCircleMap_surface hθ B.isCircleMap_surface hfs)
    (hmu A.isCircleMap_grading P.isCircleMap_grading B.isCircleMap_grading hfg) hbij
    (fun z hz => by
      obtain ⟨k, hk, rfl⟩ := L.exists_eq_two_mul hoA d hz
      exact ⟨k, (le_abs_self k).trans_lt hk, rfl⟩)
    (fun z hz => by
      obtain ⟨k, hk, rfl⟩ := L.exists_eq_two_mul hoP dP ((hP z).symm.trans_ne hz)
      exact ⟨k, Int.lt_add_one_iff.1 ((le_abs_self k).trans_lt (by exact_mod_cast hk)), rfl⟩)
    ((congrArg (fun U : Submodule ℂ dP.homology => finrank ℂ ↥U) (hP _)).trans
      (by exact_mod_cast L.finrank_topEigenspace h.succ_pos hoP hprod dP))
    (inf_le_right.trans (hnull.maxGenEigenspace_le L dP))
  exact ⟨s', hA ▸ hB ▸ hs'⟩

/-- **Joined manifolds** have the same top summand. -/
theorem Joined.hasSameSummands (h : A.Joined B) : HasSameSummands A B L := by
  induction h with
  | rel A B h =>
    obtain h | h | h := h
    exacts [h.hasSameSummands L, h.hasSameSummands L, h.hasSameSummands L]
  | refl A => exact (isMultiple_self A).hasSameSummands L
  | symm A B _ ih =>
    intro b d' ε' hε' a d ε hε
    obtain ⟨s, hs⟩ := ih d hε d' hε'
    refine ⟨s, fun i q => ?_⟩
    rw [hs i (q + s), add_assoc, CharTwo.add_self_eq_zero, add_zero]
  | trans A C B _ _ ih ih' =>
    intro a d ε hε b d' ε' hε'
    obtain ⟨c, ⟨dC⟩⟩ := L.exists_data C
    obtain ⟨εC, hεC⟩ := L.exists_isParity dC
    obtain ⟨s, hs⟩ := ih d hε dC hεC
    obtain ⟨s', hs'⟩ := ih' dC hεC d' hε'
    exact ⟨s + s', fun i q => by rw [hs, hs', add_assoc]⟩

end Marked

end FurtherProofs.InstantonKnot
