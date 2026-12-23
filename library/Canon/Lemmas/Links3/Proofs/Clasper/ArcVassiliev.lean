import Canon.Clasper.VkEquivalence
import Canon.Lemmas.Clasper.TreeSurgery.CurveOps
import Canon.Lemmas.Links3.Proofs.Clasper.VassilievFiltration
import Canon.Other.Proofs.Lemmas.FiniteType.Proper.Vassiliev

/-!
# The Vassiliev–Goussarov filtration of links with arcs

For links with arcs the official filtration, `Clasper.Link.vassilievFiltration`, is one of the free
abelian group on the classes of the links of one pattern. The proofs use one free abelian group for
the links of all patterns. Inside it the two filtrations agree, and so do the two relations of
`V_k`-equivalence.

## Main definitions and results

* `Published3.Links.arcLinkClass`: the classes of the links of a pattern among all classes.
* `Published3.Links.mem_iSup_vassilievFiltration_iff`: the filtrations agree.
* `Published3.Links.isVkEquivalent_iff`: the relations of `V_k`-equivalence agree.
-/

open Set Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

open Clasper (CurveParam)
open Canon (ProperLink ProperLinkType ManifoldOrientation SingularProperLink)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a k : ℕ} {P : Fin a × Bool → M}

/-- The class in the proofs of an official link with arcs. -/
def arcLinkClass : Quot (Clasper.Link.Equivalent (I := J) (M := M) (P := P) (c := c)) →
    ProperLinkType J M c a :=
  Quot.map Clasper.Link.toProperLink fun _ _ h => h.isIsotopic_toProperLink

/-- Official links of one pattern with the same class in the proofs are equivalent. -/
theorem arcLinkClass_injective : Injective (arcLinkClass (J := J) (P := P) (c := c)) := by
  intro x y h
  induction x using Quot.ind with | mk γ => ?_
  induction y using Quot.ind with | mk γ' => ?_
  exact Quot.sound (Clasper.Link.Equivalent.of_isIsotopic
    ((Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact h)))

/-- Sums of classes of official links of one pattern, as sums of classes of the proofs. -/
def arcLinkSum : FreeAbelianGroup (Quot (Clasper.Link.Equivalent (I := J) (M := M) (P := P)
    (c := c))) →+ (ProperLinkType J M c a →₀ ℤ) :=
  FreeAbelianGroup.lift fun x => Finsupp.single (arcLinkClass x) 1

open scoped Classical in
/-- Sums of classes of the proofs, without the terms that have another pattern. -/
def arcLinkPart : (ProperLinkType J M c a →₀ ℤ) →+
    FreeAbelianGroup (Quot (Clasper.Link.Equivalent (I := J) (M := M) (P := P) (c := c))) :=
  Finsupp.liftAddHom fun y => (zmultiplesHom _)
    (if h : ∃ x, arcLinkClass x = y then FreeAbelianGroup.of h.choose else 0)

/-- The part of a class that comes from an official link is the class of this link. -/
theorem arcLinkPart_single (x : Quot (Clasper.Link.Equivalent (I := J) (M := M) (P := P)
    (c := c))) (n : ℤ) :
    arcLinkPart (Finsupp.single (arcLinkClass x) n) = n • FreeAbelianGroup.of x := by
  have h : ∃ x', arcLinkClass x' = arcLinkClass x := ⟨x, rfl⟩
  rw [arcLinkPart, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, dif_pos h,
    arcLinkClass_injective h.choose_spec]

/-- Nothing is lost when the classes of a pattern are put among all classes. -/
theorem arcLinkPart_arcLinkSum (x : FreeAbelianGroup (Quot (Clasper.Link.Equivalent (I := J)
    (M := M) (P := P) (c := c)))) : arcLinkPart (arcLinkSum x) = x := by
  have h : (arcLinkPart (J := J) (P := P) (c := c)).comp arcLinkSum = AddMonoidHom.id _ :=
    FreeAbelianGroup.lift_ext _ _ fun x => by simp [arcLinkSum, arcLinkPart_single]
  exact DFunLike.congr_fun h x

/-- The converted link has the same curves. -/
theorem sameCurves_toProperLink (γ : Clasper.Link J M P c) :
    SameCurves γ.curves γ.toProperLink.circle γ.toProperLink.arc :=
  ⟨fun _ _ => rfl, fun i t => by simp [Clasper.Link.curves]⟩

/-- The official generators of the filtration are in the filtration of the proofs. -/
theorem arcLinkSum_mem (hJ : HasBoundaryFunctions J M) {o : ManifoldOrientation J M}
    {F : (Fin k → ℝ) → CurveParam a c → M} {A B : Fin k → CurveParam a c}
    (hF : Clasper.Link.vassilievFiltration.IsUnfolding (Manifold.Orientation.ofOther o) F A B)
    {R : (Fin k → Bool) → Clasper.Link J M P c} (hR : ∀ ε, (R ε).curves = F fun l =>
      if ε l then 1 else -1) :
    arcLinkSum (∑ ε : Fin k → Bool, (∏ l, if ε l then (1 : ℤ) else (-1)) •
      FreeAbelianGroup.of (Quot.mk _ (R ε))) ∈ Canon.vassilievFiltration c a o k := by
  have hP : ∀ i : Fin a, F 0 (Sum.inl (i, 0)) = P (i, false) ∧ F 0 (Sum.inl (i, 1)) = P (i, true) :=
    fun i => by
      obtain ⟨h0, h1⟩ := (hF.2.2 fun l => if (true : Bool) then 1 else -1).2.2.1 i
      rw [← h0, ← h1, ← hR fun _ => true]
      exact ⟨(R _).arc_zero i, (R _).arc_one i⟩
  set γ := Clasper.SingularLink.ofUnfolding hF hP
  have hmem : ∀ p, p ∈ γ.doublePoints ↔ ∃ l, F 0 (A l) = p :=
    Clasper.SingularLink.mem_doublePoints_ofMarked _ _ _ _ _ _ _ _ _
  have h0 : SameCurves (F 0) (fun j t => F 0 (Sum.inr (j, 2 * Real.pi * t)))
      fun i t => F 0 (Sum.inl (i, projIcc 0 1 zero_le_one t)) := ⟨fun _ _ => rfl, by simp⟩
  obtain ⟨S, hc, ha, hD⟩ := (exists_singularLink_iff hJ h0 hP _).1 ⟨γ, rfl, rfl⟩
  have hU : IsUnfolded S F A B := ⟨hF.1, hF.2.1, hc ▸ ha ▸ h0, fun u => (hF.2.2 u).1,
    fun u => (hF.2.2 u).2.1, fun u => (hF.2.2 u).2.2.1, fun u => (hF.2.2 u).2.2.2.1⟩
  set f : Fin k → S.doublePoints := fun l => ⟨F 0 (A l), hD ▸ (hmem _).2 ⟨l, rfl⟩⟩
  have hbij : Bijective f := by
    refine (Fintype.bijective_iff_surjective_and_card f).2 ⟨fun x => ?_, ?_⟩
    · obtain ⟨l, hl⟩ := (hmem x).1 (hD.subset x.2)
      exact ⟨l, Subtype.ext hl⟩
    · rw [Fintype.card_fin, Fintype.card_coe, hD,
        Clasper.SingularLink.card_doublePoints_ofUnfolding]
  have key := hU.sum_mem hJ (Equiv.ofBijective f hbij).symm (σ := fun _ => 1) (o := o)
    (fun x => congrArg Subtype.val ((Equiv.ofBijective f hbij).apply_symm_apply x))
    (fun l => by simpa using isPositiveFrame_ofOther.1 ((hF.2.2 0).2.2.2.2 l rfl))
    (T := fun δ => (R δ).toProperLink) fun δ => hR δ ▸ sameCurves_toProperLink (R δ)
  refine Eq.subst (motive := (· ∈ Canon.vassilievFiltration c a o k)) ?_ key
  rw [map_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [map_zsmul, arcLinkSum, FreeAbelianGroup.lift_apply_of, Finsupp.smul_single, smul_eq_mul,
    mul_one]
  rfl

/-- The generators of the filtration of the proofs have their parts in the official one. -/
theorem arcLinkPart_mem (hJ : HasBoundaryFunctions J M) (hdim : finrank ℝ E = 3)
    {o : ManifoldOrientation J M} {S : SingularProperLink J M c a}
    {F : (Fin k → ℝ) → CurveParam a c → M} {A B : Fin k → CurveParam a c} (hF : IsUnfolded S F A B)
    (hpos : ∀ (u : Fin k → ℝ) (l : Fin k), u l = 0 →
      Canon.IsPositiveFrame (o.orient (F u (A l))) (![Clasper.velocity J (F u) (A l),
        Clasper.velocity J (F u) (B l),
        Clasper.drift J F u l (A l) - Clasper.drift J F u l (B l)] ∘ Fin.cast hdim))
    {T : (Fin k → Bool) → ProperLink J M c a}
    (hT : ∀ δ, SameCurves (F fun l => if δ l then 1 else -1) (T δ).circle (T δ).arc) :
    arcLinkPart (∑ δ : Fin k → Bool, Finsupp.single (T δ).type (∏ l, if δ l then (1 : ℤ) else -1)) ∈
      ⨆ γ₀ : Clasper.Link J M P c,
        Clasper.Link.vassilievFiltration (Manifold.Orientation.ofOther o) γ₀ k := by
  have hends : ∀ δ i, (T δ).arc i 0 = F 0 (Sum.inl (i, 0)) ∧ (T δ).arc i 1 = F 0 (Sum.inl (i, 1)) :=
    fun δ i => ⟨((hT δ).2 i 0).trans (hF.ends _ i).1, ((hT δ).2 i 1).trans (hF.ends _ i).2⟩
  by_cases hP : ∀ i : Fin a,
    F 0 (Sum.inl (i, 0)) = P (i, false) ∧ F 0 (Sum.inl (i, 1)) = P (i, true)
  · have hR := fun δ => exists_link_sameCurves (P := P) hJ (T δ) fun i =>
      ⟨(hends δ i).1.trans (hP i).1, (hends δ i).2.trans (hP i).2⟩
    choose R hR using hR
    have hRF : ∀ δ, (R δ).curves = F fun l => if δ l then 1 else -1 := fun δ => funext fun x =>
      ((hR δ).point_eq x).symm.trans ((hT δ).point_eq x)
    have hU : Clasper.Link.vassilievFiltration.IsUnfolding (Manifold.Orientation.ofOther o) F A B :=
      ⟨hF.arc_contMDiff, hF.circle_contMDiff, fun u => ⟨hF.velocity_ne_zero u, hF.isProper u,
        hF.ends u, hF.eq_iff u, fun l hl => isPositiveFrame_ofOther.2 ⟨hdim, hpos u l hl⟩⟩⟩
    refine AddSubgroup.mem_iSup_of_mem (R fun _ => true) (AddSubgroup.subset_closure
      ⟨F, A, B, R, hU, ?_, hRF, ?_⟩)
    · rw [hRF]
      exact Clasper.TreeSurgery.curveHomotopic_of_isUnfolding hU _
    · rw [map_sum]
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [← arcLinkPart_single, ← show arcLinkClass (Quot.mk _ (R δ)) = (T δ).type from
        Quot.sound (hR δ).isIsotopic]
  · rw [map_sum, Finset.sum_eq_zero]
    · exact AddSubgroup.zero_mem _
    · intro δ _
      rw [arcLinkPart, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, dif_neg, smul_zero]
      rintro ⟨x, hx⟩
      induction x using Quot.ind with | mk γ => ?_
      refine hP fun i => ?_
      obtain ⟨h0, h1⟩ := Prod.mk.inj (congrFun (congrArg Canon.ProperLinkType.ends hx) i)
      rw [← (hends δ i).1, ← (hends δ i).2, ← h0, ← h1]
      simpa using ⟨γ.arc_zero i, γ.arc_one i⟩

/-- **The Vassiliev–Goussarov filtration.** In an oriented 3-manifold with smooth boundary a sum of
classes of links of one pattern is in the `k`-th term of the official filtration exactly when it is
in the `k`-th term of that of the proofs. -/
theorem mem_iSup_vassilievFiltration_iff (hJ : HasBoundaryFunctions J M) (hdim : finrank ℝ E = 3)
    (o : ManifoldOrientation J M) (x : FreeAbelianGroup (Quot (Clasper.Link.Equivalent (I := J)
      (M := M) (P := P) (c := c)))) :
    x ∈ ⨆ γ₀ : Clasper.Link J M P c,
        Clasper.Link.vassilievFiltration (Manifold.Orientation.ofOther o) γ₀ k ↔
      arcLinkSum x ∈ Canon.vassilievFiltration c a o k := by
  constructor
  · intro hx
    have h : ⨆ γ₀ : Clasper.Link J M P c, Clasper.Link.vassilievFiltration
        (Manifold.Orientation.ofOther o) γ₀ k ≤
          (Canon.vassilievFiltration c a o k).comap arcLinkSum :=
      iSup_le fun γ₀ => (AddSubgroup.closure_le _).2 <| by
        rintro _ ⟨F, A, B, R, hF, -, hR, rfl⟩
        exact arcLinkSum_mem hJ hF hR
    exact h hx
  · intro hx
    have h : Canon.vassilievFiltration c a o k ≤ (⨆ γ₀ : Clasper.Link J M P c,
        Clasper.Link.vassilievFiltration (Manifold.Orientation.ofOther o) γ₀ k).comap
          arcLinkPart := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro _ ⟨S, hS, K, hK, rfl⟩
      obtain ⟨F, A, B, T, hF, hpos, hT, hsum⟩ := exists_sum_corners_eq hJ hdim hS hK
      rw [hsum]
      exact arcLinkPart_mem hJ hdim hF hpos hT
    have := h hx
    rwa [AddSubgroup.mem_comap, arcLinkPart_arcLinkSum] at this

/-- **`V_k`-equivalence.** In an oriented 3-manifold with smooth boundary two links of one pattern
are `V_k`-equivalent exactly when they are so in the sense of the proofs. -/
theorem isVkEquivalent_iff (hJ : HasBoundaryFunctions J M) (hdim : finrank ℝ E = 3)
    (o : ManifoldOrientation J M) (γ γ' : Clasper.Link J M P c) :
    Clasper.Link.IsVkEquivalent (Manifold.Orientation.ofOther o) k γ γ' ↔
      Canon.IsVkEquivalent o k γ.toProperLink γ'.toProperLink := by
  rw [Clasper.Link.IsVkEquivalent, mem_iSup_vassilievFiltration_iff hJ hdim, map_sub]
  simp only [arcLinkSum, FreeAbelianGroup.lift_apply_of]
  rfl

end Published3.Links
