import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffine
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Proper
import Canon.Lemmas.GopakumarVafa.TautologicalCohomology.CechCount
import Canon.Lemmas.GopakumarVafa.TautologicalCohomology.LineForms
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Topology.Connected.Clopen

/-!
# The cohomology of the pulled back tautological line

For a map of degree `d > 0` from a reduced connected proper curve of genus `g` to the line, the
pull back of `O(-1)` has no non-zero sections and its first cohomology has dimension `g + d - 1`:
a section would make the coordinate ratio a constant, and the form `x 1 - c x 0` of a general
point identifies the pull back with the functions vanishing on a fibre of length `d`.

## Main results

* `GromovWitten.cohomology_pullbackTautologicalLine`.
* `GromovWitten.cohomology_pullbackTautologicalLine_pair`: the same for two copies.
-/

universe u

noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} {M N : X.Modules}

/-- A module localizes where a map bijective on all smaller opens carries it to one that does. -/
theorem IsLocalizingOn.of_bijective_app (φ : M ⟶ N) {U : X.Opens}
    (hφ : ∀ V ≤ U, Function.Bijective (φ.app V)) (h : N.IsLocalizingOn U) :
    M.IsLocalizingOn U := by
  refine ⟨fun f s ↦ ?_, fun f t ht ↦ ?_⟩
  · obtain ⟨n, t, ht⟩ := h.exists_lift f (φ.app _ s)
    obtain ⟨t', rfl⟩ := (hφ U le_rfl).2 t
    refine ⟨n, t', (hφ _ (X.basicOpen_le f)).1 ?_⟩
    rw [Hom.app_smul, ← res_app, ht]
  · obtain ⟨n, hn⟩ := h.exists_torsion f (φ.app U t) (by rw [res_app, ht, map_zero])
    exact ⟨n, (hφ U le_rfl).1 (by rw [Hom.app_smul, hn, map_zero])⟩

variable {k : Type u} [Field k] (f : X ⟶ Spec (CommRingCat.of k))

/-- The global functions of a reduced connected scheme universally closed over an algebraically
closed field are constants: the zero loci of the `x - a`, for `a` a root of an equation of `x`,
are disjoint closed sets covering the scheme. -/
theorem exists_baseToSections_eq [IsAlgClosed k] [UniversallyClosed f] [IsReduced X]
    [ConnectedSpace X] (x : Γ(X, ⊤)) : ∃ a : k, baseToSections f ⊤ a = x := by
  classical
  let c : k →+* Γ(X, ⊤) := (baseToSections f ⊤).hom
  have hc : c.IsIntegral := by
    have h : c = f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom := by
      ext a
      exact ConcreteCategory.congr_hom (X.presheaf.map_id _) _
    rw [h]
    exact (RingHom.isIntegral_of_surjective _
      (ConcreteCategory.bijective_of_isIso _).2).trans _ _
        (isIntegral_appTop_of_universallyClosed f)
  obtain ⟨p, hp, hpx⟩ := hc x
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hp, ← Polynomial.coe_eval₂RingHom,
    map_multiset_prod, Multiset.map_map] at hpx
  -- some difference has nowhere invertible value
  obtain ⟨z⟩ : Nonempty X := inferInstance
  have hmem : ∀ y : X, ∃ a ∈ p.roots, y ∉ X.basicOpen (x - c a) := fun y ↦ by
    by_contra! h
    have hu : IsUnit (X.presheaf.germ ⊤ y (Opens.mem_top y)
        (Multiset.map (fun a ↦ x - c a) p.roots).prod) := by
      rw [map_multiset_prod, Multiset.map_map]
      refine Multiset.prod_induction (p := IsUnit) _ (fun _ _ ↦ IsUnit.mul) isUnit_one
        fun u hu ↦ ?_
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hu
      exact (X.mem_basicOpen _ y (Opens.mem_top y)).1 (h a ha)
    rw [show (Multiset.map (fun a ↦ x - c a) p.roots).prod = 0 by simpa using hpx, map_zero]
      at hu
    exact not_isUnit_zero hu
  have hdisj : ∀ {a b : k} {y : X}, a ≠ b → y ∉ X.basicOpen (x - c a) →
      y ∈ X.basicOpen (x - c b) := fun {a b y} hab ha ↦ by
    have hu : IsUnit (X.presheaf.germ ⊤ y (Opens.mem_top y) (c (a - b))) :=
      ((IsUnit.mk0 (a - b) (sub_ne_zero.2 hab)).map c).map (X.presheaf.germ ⊤ y (Opens.mem_top y)).hom
    rw [show c (a - b) = (x - c b) + -(x - c a) by rw [map_sub]; ring, map_add, map_neg] at hu
    refine (X.mem_basicOpen _ y (Opens.mem_top y)).2
      ((IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu).resolve_right fun h ↦ ?_)
    exact ha ((X.mem_basicOpen _ y (Opens.mem_top y)).2 (IsUnit.neg_iff _ |>.1 h))
  obtain ⟨a, ha, hz⟩ := hmem z
  refine ⟨a, (sub_eq_zero.1 (eq_zero_of_basicOpen_eq_bot _ ?_)).symm⟩
  have hclopen : IsClopen (X.basicOpen (x - c a) : Set X) := by
    refine ⟨?_, (X.basicOpen _).2⟩
    rw [show (X.basicOpen (x - c a) : Set X) =
        ⋃ b ∈ {b : k | b ∈ p.roots ∧ b ≠ a}, (X.basicOpen (x - c b) : Set X)ᶜ by
      ext y
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_compl_iff, SetLike.mem_coe, exists_prop]
      refine ⟨fun hy ↦ ?_, fun ⟨b, hb, hyb⟩ ↦ hdisj hb.2 hyb⟩
      obtain ⟨b, hb, hyb⟩ := hmem y
      exact ⟨b, ⟨hb, fun hba ↦ hyb (hba ▸ hy)⟩, hyb⟩]
    exact (p.roots.toFinset.finite_toSet.subset
      fun b hb ↦ Multiset.mem_toFinset.2 hb.1).isClosed_biUnion
        fun b _ ↦ (X.basicOpen _).2.isClosed_compl
  exact Opens.ext ((isClopen_iff.1 hclopen).resolve_right fun h ↦
    hz (SetLike.mem_coe.1 (h ▸ Set.mem_univ z)))

end AlgebraicGeometry.Scheme.Modules

namespace GromovWitten

open AlgebraicGeometry MvPolynomial
open ClassicalLanglands (restrictFun restrictFun_restrictFun)
open Scheme.Modules (baseToSections)

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {C : Scheme.{0}} (φ : C ⟶ (projectiveLine k).left)

/-- The pull back of the tautological line is quasi-coherent. -/
theorem isQuasicoherent_pullbackTautologicalLine :
    (pullbackTautologicalLine φ).IsQuasicoherent := by
  have hV : ∀ x : C, ∃ (l : Fin 2) (V : C.Opens),
      IsAffineOpen V ∧ x ∈ V ∧ V ≤ φ ⁻¹ᵁ standardChart k l := fun x ↦ by
    obtain ⟨l, hl⟩ := Opens.mem_iSup.1 ((iSup_preimage_standardChart φ).ge
      (show x ∈ (⊤ : C.Opens) from trivial))
    obtain ⟨V, hV, hxV, hle⟩ := exists_isAffineOpen_mem_and_subset hl
    exact ⟨l, V, hV, hxV, hle⟩
  choose l V hV hxV hle using hV
  have := Scheme.Modules.isQuasicoherent_unit C
  refine Scheme.Modules.isQuasicoherent_of_isLocalizingOn _ V hV
    (top_le_iff.1 fun x _ ↦ Opens.mem_iSup.2 ⟨x, hxV x⟩) fun x ↦ ?_
  exact .of_bijective_app (coordinateForm φ (l x))
    (fun T hT ↦ bijective_coordinateForm_app φ (hT.trans (hle x)))
    (Scheme.Modules.isLocalizingOn_of_isAffineOpen (hV x))

variable [IsAlgClosed k] [IsProper (φ ≫ (projectiveLine k).hom)] [IsReduced C] [ConnectedSpace C]

/-- A map of positive degree from a curve has no non-zero section of the pull back of `O(-1)`. -/
theorem eq_zero_of_section_pullbackTautologicalLine (hdim : topologicalKrullDim C ≤ 1)
    {η : (projectiveLine k).left} (hη : IsGenericPoint η Set.univ) (hd : 0 < φ.finrank η)
    (z : Γ(pullbackTautologicalLine φ, ⊤)) : z = 0 := by
  have : IsProper φ := .of_comp φ (projectiveLine k).hom
  have := LocallyOfFiniteType.isLocallyNoetherian (φ ≫ (projectiveLine k).hom)
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (φ ≫ (projectiveLine k).hom)
  have : IsNoetherian C := {}
  obtain ⟨h, -, hηV, -, ⟨hfree, hfin⟩, hrank⟩ := exists_free_chart φ hdim hη
  have := isIntegral_projectiveLine k hη
  let V := (projectiveLine k).left.basicOpen h
  have : Nonempty V := ⟨⟨η, hηV⟩⟩
  have hV0 : V ≤ standardChart k 0 := (projectiveLine k).left.basicOpen_le h
  have hle : φ ⁻¹ᵁ V ≤ φ ⁻¹ᵁ standardChart k 0 := φ.preimage_mono hV0
  let := (φ.app V).hom.toAlgebra
  let R := Γ((projectiveLine k).left, V)
  let A := Γ(C, φ ⁻¹ᵁ V)
  have hinj : ∀ τ : R, algebraMap R A τ = 0 → τ = 0 := fun τ hτ ↦ by
    let b := Module.finBasisOfFinrankEq R A hrank
    have h0 : τ • b ⟨0, hd⟩ = 0 := by rw [Algebra.smul_def, hτ, zero_mul]
    exact (smul_eq_zero.1 h0).resolve_right (b.ne_zero _)
  obtain ⟨c₀, hc₀⟩ := Scheme.Modules.exists_baseToSections_eq (φ ≫ (projectiveLine k).hom)
    (show Γ(C, ⊤) from (coordinateForm φ 0).app ⊤ z)
  obtain ⟨c₁, hc₁⟩ := Scheme.Modules.exists_baseToSections_eq (φ ≫ (projectiveLine k).hom)
    (show Γ(C, ⊤) from (coordinateForm φ 1).app ⊤ z)
  have hz := coordinateForm_app_top φ z
  rw [← hc₀, ← hc₁, restrictFun_baseToSections, restrictFun_baseToSections] at hz
  -- the ratio of the coordinates is no constant
  have h₀ : c₀ = 0 := by
    by_contra hne
    refine coordinateRatio_sub_constant_ne_zero k (c₁ * c₀⁻¹)
      (map_injective_of_isIntegral (projectiveLine k).left (homOfLE hV0) ?_)
    rw [map_zero]
    refine hinj _ ((ConcreteCategory.congr_hom (φ.naturality (homOfLE hV0).op) _).trans ?_)
    show restrictFun hle (fibreFunction φ (c₁ * c₀⁻¹)) = 0
    rw [← pointValue_zero, pointValue, coordinateValue_self, mul_one, map_mul, hz, mul_assoc,
      ← map_mul, mul_inv_cancel₀ hne, map_one, mul_one, sub_self, map_zero]
  have h₁ : c₁ = 0 := by
    rw [h₀, map_zero, mul_zero] at hz
    by_contra hne
    have hu := ((IsUnit.mk0 c₁ hne).map (baseToSections (φ ≫ (projectiveLine k).hom)
      (φ ⁻¹ᵁ standardChart k 0)).hom).map (restrictFun hle)
    rw [show baseToSections (φ ≫ (projectiveLine k).hom) (φ ⁻¹ᵁ standardChart k 0) c₁ = 0 from hz,
      map_zero, isUnit_zero_iff] at hu
    have : Nontrivial A := ⟨_, _, (Module.finBasisOfFinrankEq R A hrank).ne_zero ⟨0, hd⟩⟩
    exact zero_ne_one hu
  have hform : ∀ l, (coordinateForm φ l).app ⊤ z = 0 := by
    intro l
    fin_cases l
    · exact hc₀.symm.trans (by rw [h₀, map_zero])
    · exact hc₁.symm.trans (by rw [h₁, map_zero])
  refine TopCat.Sheaf.eq_of_locally_eq'
    ⟨(pullbackTautologicalLine φ).presheaf, (pullbackTautologicalLine φ).isSheaf⟩
    (fun l ↦ φ ⁻¹ᵁ standardChart k l) ⊤ (fun l ↦ homOfLE le_top)
    (iSup_preimage_standardChart φ).ge _ _ fun l ↦ ?_
  refine (bijective_coordinateForm_app φ (l := l) le_rfl).1 ?_
  show (coordinateForm φ l).app _ ((pullbackTautologicalLine φ).res le_top z) =
    (coordinateForm φ l).app _ ((pullbackTautologicalLine φ).res le_top 0)
  refine ((Scheme.Modules.res_app (coordinateForm φ l) le_top z).symm.trans ?_).trans
    (Scheme.Modules.res_app (coordinateForm φ l) le_top 0)
  rw [hform, map_zero]

/-- **The obstruction space of a cover of the zero section**: for a map of degree `d > 0` from
a curve of genus `g` the pull back of `O(-1)` has no sections and its first cohomology has
dimension `g + d - 1`. -/
theorem cohomology_pullbackTautologicalLine [HasDerivedCategory.{1} C.Modules]
    [HasDerivedCategory.{1} (ModuleCat.{0} k)] (hdim : topologicalKrullDim C ≤ 1)
    {η : (projectiveLine k).left} (hη : IsGenericPoint η Set.univ) {g d : ℕ}
    (hd : φ.finrank η = d) (hpos : 0 < d)
    (hg : Module.finrank k (Scheme.Modules.cohomologyModule (φ ≫ (projectiveLine k).hom)
      (SheafOfModules.unit C.ringCatSheaf) 1) = g) :
    (∀ z : Γ(pullbackTautologicalLine φ, ⊤), z = 0) ∧
      Module.Finite k (Scheme.Modules.cohomologyModule (φ ≫ (projectiveLine k).hom)
        (pullbackTautologicalLine φ) 1) ∧
      Module.finrank k (Scheme.Modules.cohomologyModule (φ ≫ (projectiveLine k).hom)
        (pullbackTautologicalLine φ) 1) = g + d - 1 := by
  classical
  subst hd
  let f := φ ≫ (projectiveLine k).hom
  have : IsProper φ := .of_comp φ (projectiveLine k).hom
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian C := {}
  have : C.IsSeparated := Scheme.Modules.isSeparated_of_spec f
  have : IsNoetherianRing ↑(CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  have hzero := eq_zero_of_section_pullbackTautologicalLine φ hdim hη hpos
  obtain ⟨c, W, hW⟩ := exists_isFibreChart φ hdim hη
  obtain ⟨Λ, hΛ, hΛ', hΛk⟩ := hW.exists_quotient
  obtain ⟨S, hS, hScov⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp
    (NoetherianSpace.isCompact (awayFibre φ c : Set C))
  have : Fintype S := hS.fintype
  let U : Fin (Fintype.card S + 1) → C.Opens :=
    Fin.cons W fun i ↦ ((Fintype.equivFin S).symm i).1.1
  have haff : ∀ i, IsAffineOpen (U i) :=
    Fin.cases hW.isAffineOpen fun i ↦ ((Fintype.equivFin S).symm i).1.2
  have hS' : ∀ x, x ∈ awayFibre φ c ↔ ∃ V : S, x ∈ V.1.1 := fun x ↦ by
    rw [← SetLike.mem_coe, hScov]
    simp
  have hsub : ∀ i : Fin (Fintype.card S), U i.succ ≤ awayFibre φ c := fun i x hx ↦
    (hS' x).2 ⟨_, hx⟩
  have hU : ⨆ i, U i = ⊤ := by
    refine top_le_iff.1 fun x _ ↦ ?_
    suffices hx : x ∈ W ∨ x ∈ awayFibre φ c by
      rcases hx with hx | hx
      · exact Opens.mem_iSup.2 ⟨0, hx⟩
      · obtain ⟨V, hV⟩ := (hS' x).1 hx
        exact Opens.mem_iSup.2 ⟨(Fintype.equivFin S V).succ, by simpa [U] using hV⟩
    by_cases h0 : x ∈ φ ⁻¹ᵁ standardChart k 0
    · rcases hW.cover h0 with hx | hx
      exacts [.inl hx, .inr (.inl (pointValue_zero φ c ▸ hx))]
    obtain ⟨l, hl⟩ := Opens.mem_iSup.1 ((iSup_preimage_standardChart φ).ge
      (show x ∈ (⊤ : C.Opens) from trivial))
    obtain rfl : l = 1 := by fin_cases l <;> simp_all
    refine .inr (.inr ((C.mem_basicOpen _ x hl).2 ?_))
    rw [pointValue, coordinateValue_self, map_sub, map_one]
    refine IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ fun hu ↦ h0 ?_
    rw [map_mul] at hu
    have h : x ∈ C.basicOpen (coordinateValue φ 0 1) :=
      (C.mem_basicOpen _ x hl).2 (isUnit_of_mul_isUnit_right hu)
    rw [coordinateValue, ← φ.preimage_basicOpen, basicOpen_coordinateRatio_eq] at h
    exact h.2
  have := isQuasicoherent_pullbackTautologicalLine φ
  have := Scheme.Modules.isQuasicoherent_unit C
  have := Scheme.Modules.finite_cohomology_of_coherent f
    (M := SheafOfModules.unit C.ringCatSheaf)
    ⟨inferInstance, fun V _ ↦ (inferInstance : Module.Finite Γ(C, V) Γ(C, V))⟩ 1
  have : Nontrivial Γ(C, ⊤) :=
    (C.presheaf.germ ⊤ (Classical.arbitrary C) trivial).hom.domain_nontrivial
  obtain ⟨hfin, hcount⟩ := Scheme.Modules.finrank_cohomology_one_add_one f U hU haff
    (pointForm φ c) 0
    (fun b hb T hT ↦ by
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hb
      exact bijective_pointForm_app φ (hT.trans (hsub i)))
    Λ hΛ
    (fun m ↦ (hΛ' m).trans ⟨fun ⟨m', hm'⟩ ↦ by
      obtain ⟨z, rfl⟩ := (bijective_coordinateForm_app φ hW.le).2 m'
      exact ⟨z, (pointForm_app_of_le φ hW.le z).trans hm'⟩,
      fun ⟨z, hz⟩ ↦ ⟨_, (pointForm_app_of_le φ hW.le z).symm.trans hz⟩⟩)
    hΛk hzero (show Γ(SheafOfModules.unit C.ringCatSheaf, ⊤) from (1 : Γ(C, ⊤)))
    (show (1 : Γ(C, ⊤)) ≠ 0 from one_ne_zero)
    (fun z ↦ by
      obtain ⟨a, ha⟩ := Scheme.Modules.exists_baseToSections_eq f (show Γ(C, ⊤) from z)
      exact ⟨a, (mul_one (baseToSections f ⊤ a)).trans ha⟩)
  exact ⟨hzero, hfin, Nat.eq_sub_of_add_eq (hcount.trans (by rw [hg]))⟩

/-- The same for a pair of copies, the normal bundle of the zero section of the threefold:
no sections and first cohomology of dimension `2 g - 2 + 2 d`. -/
theorem cohomology_pullbackTautologicalLine_pair [HasDerivedCategory.{1} C.Modules]
    [HasDerivedCategory.{1} (ModuleCat.{0} k)] (hdim : topologicalKrullDim C ≤ 1)
    {η : (projectiveLine k).left} (hη : IsGenericPoint η Set.univ) {g d : ℕ}
    (hd : φ.finrank η = d) (hpos : 0 < d)
    (hg : Module.finrank k (Scheme.Modules.cohomologyModule (φ ≫ (projectiveLine k).hom)
      (SheafOfModules.unit C.ringCatSheaf) 1) = g) :
    (∀ v : Fin 2 → Γ(pullbackTautologicalLine φ, ⊤), v = 0) ∧
      Module.Finite k (Fin 2 → Scheme.Modules.cohomologyModule (φ ≫ (projectiveLine k).hom)
        (pullbackTautologicalLine φ) 1) ∧
      (Module.finrank k (Fin 2 → Scheme.Modules.cohomologyModule (φ ≫ (projectiveLine k).hom)
        (pullbackTautologicalLine φ) 1) : ℤ) = 2 * g - 2 + 2 * d := by
  obtain ⟨hzero, hfin, hrank⟩ := cohomology_pullbackTautologicalLine φ hdim hη hd hpos hg
  refine ⟨fun v ↦ funext fun i ↦ hzero (v i), inferInstance, ?_⟩
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, hrank, smul_eq_mul]
  omega

end GromovWitten

end
