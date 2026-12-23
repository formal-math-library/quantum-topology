/-
Boundaries and products of chains on moduli spaces of surfaces with open and closed boundaries.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Classes

/-!
# Boundaries and products of chains on moduli spaces of surfaces

The products of chains on moduli spaces of surfaces with open and closed boundaries exist and are
unique.  The boundary map and the products agree with those of the chains on classes of families.

## Main results

* `FurtherNotions.OpenClosedModuli.classEquiv_boundary`: the boundary map is that of classes.
* `FurtherNotions.OpenClosedModuli.isProductMap_iff`: products of chains are those of classes.
-/

open CategoryTheory Simplicial ChainFactorization ChainFactorization.EilenbergZilber Function
  Module StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open FurtherNotions OrientedSimplicialSet SurfaceChains

variable {L : Type u} {α α' β β' γ γ' : OpenClosedBoundary L} {K : Type u} [CommRing K] {d e e' : ℤ}
  {n : ℕ}

theorem boundary_classEquiv (x : TwistedSimplex (det K d α β) n e) :
    OrientedSimplicialSet.boundary K d _ (classEquiv K d α β (surfaceChain x)) =
      classEquiv K d α β (SurfaceChains.faceSum ⟨n, e, x⟩) := by
  obtain ⟨o, r, h⟩ := exists_line_eq x
  rw [classEquiv_surfaceChain, toChain_eq h, map_smul, boundary_chain]
  cases n with
  | zero => exact (smul_zero r).trans (map_zero _).symm
  | succ n =>
    rw [OrientedSimplicialSet.faceSum, SurfaceChains.faceSum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, classEquiv_surfaceChain, toChain_comap _ h, smul_comm]
    exact congrArg (fun σ => _ • r • chain K d σ)
      (OrientedFamily.map_cls (SimplexCategory.δ i) ⟨x.1, o⟩)

theorem classEquiv_boundary (x : SurfaceChains (det K d α β)) :
    classEquiv K d α β (SurfaceChains.boundary (det K d α β) x) =
      OrientedSimplicialSet.boundary K d _ (classEquiv K d α β x) :=
  LinearMap.congr_fun
    (f := (classEquiv K d α β).toLinearMap ∘ₗ SurfaceChains.boundary (det K d α β))
    (g := OrientedSimplicialSet.boundary K d _ ∘ₗ (classEquiv K d α β).toLinearMap)
    (hom_ext fun x => (congrArg _ (boundary_surfaceChain x)).trans (boundary_classEquiv x).symm) x

theorem map_cls_left {p q : ℕ} (S : Finset ℕ) {X : OpenClosedFamily α β p}
    (o : PairOrientation (outgoingEnds X)) : ((surfaceCategory L).hom α β).simplices.map
      (gop (p + q) p (EZ.lv S) (EZ.lv_mono S)).op (OrientedFamily.cls ⟨X, o⟩) =
        OrientedFamily.cls ⟨X.comap (pathVertex p S), comapOrientation (pathVertex p S) o⟩ :=
  OrientedFamily.map_cls _ ⟨X, o⟩

theorem map_cls_right {p q : ℕ} (S : Finset ℕ) {X : OpenClosedFamily α β q}
    (o : PairOrientation (outgoingEnds X)) : ((surfaceCategory L).hom α β).simplices.map
      (gop (p + q) q (fun k => k - EZ.lv S k) (EZ.bmono S)).op (OrientedFamily.cls ⟨X, o⟩) =
        OrientedFamily.cls ⟨X.comap (pathVertex q (Finset.range (p + q) \ S)),
          comapOrientation (pathVertex q (Finset.range (p + q) \ S)) o⟩ := by
  refine (OrientedFamily.map_cls _ ⟨X, o⟩).trans
    (congrArg (fun θ => OrientedFamily.cls ⟨X.comap θ, comapOrientation θ o⟩)
      (funext fun k => Fin.ext ?_))
  exact congrArg (min · q) (Nat.sub_eq_of_eq_add
    (EZ.lv_compl S k.1 (show k.1 ≤ p + q from Nat.le_of_lt_succ k.2)).symm)

/-- A way of joining two simplices with sections to one is compatible with a pairing of classes. -/
def IsCompatible
    (P : OrientedPairing ((surfaceCategory L).hom α α') ((surfaceCategory L).hom β β')
      ((surfaceCategory L).hom γ γ'))
    (R : ∀ {n : ℕ} {e e' : ℤ}, TwistedSimplex (det K d α α') n e →
      TwistedSimplex (det K d β β') n e' → TwistedSimplex (det K d γ γ') n (e + e') → Prop) :
    Prop :=
  (∀ {n e e'} (x : TwistedSimplex (det K d α α') n e) (y : TwistedSimplex (det K d β β') n e'),
    ∃ z, R x y z) ∧
  ∀ {n e e'} {x : TwistedSimplex (det K d α α') n e} {y : TwistedSimplex (det K d β β') n e'} {z},
    R x y z → ∀ {o : PairOrientation (outgoingEnds x.1)} {o' : PairOrientation (outgoingEnds y.1)}
      {r r' : K}, line x = r • o.power K d → line y = r' • o'.power K d →
        ∃ o'' : PairOrientation (outgoingEnds z.1), line z = (r * r') • o''.power K d ∧
          P.toFun n (OrientedFamily.cls ⟨x.1, o⟩) (OrientedFamily.cls ⟨y.1, o'⟩) =
            OrientedFamily.cls ⟨z.1, o''⟩

namespace IsCompatible

variable {P : OrientedPairing ((surfaceCategory L).hom α α') ((surfaceCategory L).hom β β')
    ((surfaceCategory L).hom γ γ')}
  {R : ∀ {n : ℕ} {e e' : ℤ}, TwistedSimplex (det K d α α') n e →
    TwistedSimplex (det K d β β') n e' → TwistedSimplex (det K d γ γ') n (e + e') → Prop}
  (hR : IsCompatible P R)

include hR

theorem cross_toChain {p q : ℕ} (x : TwistedSimplex (det K d α α') p e)
    (y : TwistedSimplex (det K d β β') q e')
    (z : Finset ℕ → TwistedSimplex (det K d γ γ') (p + q) (e + e'))
    (h : ∀ S ∈ (Finset.range (p + q)).powersetCard p, R (x.comap (pathVertex p S))
      (y.comap (pathVertex q (Finset.range (p + q) \ S))) (z S)) :
    P.cross K d (toChain x) (toChain y) = (((e * q).negOnePow : ℤ) : K) •
      ∑ S ∈ (Finset.range (p + q)).powersetCard p, (EZ.sgn p S : K) • toChain (z S) := by
  obtain ⟨o, r, hr⟩ := exists_line_eq x
  obtain ⟨o', r', hr'⟩ := exists_line_eq y
  have key : ∀ S ∈ (Finset.range (p + q)).powersetCard p, toChain (z S) =
      (r * r') • chain K d (P.term (p + q) (OrientedFamily.cls ⟨x.1, o⟩)
        (OrientedFamily.cls ⟨y.1, o'⟩) S) := fun S hS => by
    obtain ⟨o'', hz, ho⟩ := hR.2 (h S hS) (line_comap _ hr) (line_comap _ hr')
    rw [toChain_eq hz, ← ho, OrientedPairing.term, map_cls_left, map_cls_right]
    rfl
  rw [toChain_eq hr, toChain_eq hr', map_smul, map_smul, LinearMap.smul_apply, smul_smul,
    mul_comm r', OrientedPairing.cross_chain, OrientedPairing.shuffle, OrientedFamily.degree_cls,
    (Finset.sum_congr rfl fun S hS => by rw [key S hS, smul_comm] :
      ∑ S ∈ (Finset.range (p + q)).powersetCard p, (EZ.sgn p S : K) • toChain (z S) = _),
    ← Finset.smul_sum, smul_comm]
  by_cases he : e = d * x.1.degree
  · exact congrArg (fun k : ℤ => (((k * q).negOnePow : ℤ) : K) • _) he.symm
  · rw [eq_zero_of_ne hr he, zero_mul, zero_smul, smul_zero, smul_zero]

theorem isProductMap_iff {f : SurfaceChains (det K d α α') →ₗ[K] SurfaceChains (det K d β β') →ₗ[K]
    SurfaceChains (det K d γ γ')} : IsProductMap R f ↔
      ∀ x y, classEquiv K d γ γ' (f x y) =
        P.cross K d (classEquiv K d α α' x) (classEquiv K d β β' y) := by
  have key : ∀ {p q : ℕ} {e e'} (x : TwistedSimplex (det K d α α') p e)
      (y : TwistedSimplex (det K d β β') q e')
      (z : Finset ℕ → TwistedSimplex (det K d γ γ') (p + q) _),
      (∀ S ∈ (Finset.range (p + q)).powersetCard p, R (x.comap (pathVertex p S))
        (y.comap (pathVertex q (Finset.range (p + q) \ S))) (z S)) →
      P.cross K d (classEquiv K d α α' (surfaceChain x)) (classEquiv K d β β' (surfaceChain y)) =
        classEquiv K d γ γ' ((((e * q).negOnePow : ℤ) : K) •
          ∑ S ∈ (Finset.range (p + q)).powersetCard p,
            (EZ.sgn p S : K) • surfaceChain (z S)) := fun {p q} _ _ x y z h => by
    rw [classEquiv_surfaceChain, classEquiv_surfaceChain, hR.cross_toChain x y z h, map_smul,
      map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun S _ => by rw [map_smul, classEquiv_surfaceChain])
  refine ⟨fun h x y => ?_, fun h p q e e' x y z hz => (classEquiv K d γ γ').injective ?_⟩
  · refine LinearMap.congr_fun (LinearMap.congr_fun
      (f := f.compr₂ (classEquiv K d γ γ').toLinearMap)
      (g := (P.cross K d).compl₁₂ (classEquiv K d α α').toLinearMap
        (classEquiv K d β β').toLinearMap)
      (hom_ext_ofOriented fun {p} x => hom_ext_ofOriented fun {q} y => ?_) x) y
    choose z hz using fun S : Finset ℕ => hR.1 ((ofOriented x).comap (pathVertex (n := p + q) p S))
      ((ofOriented y).comap (pathVertex q (Finset.range (p + q) \ S)))
    exact (congrArg _ (h (ofOriented x) (ofOriented y) z fun S _ => hz S)).trans
      (key _ _ z fun S _ => hz S).symm
  · rw [h, key x y z hz]

theorem existsUnique_isProductMap : ∃! f : SurfaceChains (det K d α α') →ₗ[K]
    SurfaceChains (det K d β β') →ₗ[K] SurfaceChains (det K d γ γ'), IsProductMap R f :=
  ⟨((P.cross K d).compl₁₂ (classEquiv K d α α').toLinearMap
      (classEquiv K d β β').toLinearMap).compr₂ (classEquiv K d γ γ').symm.toLinearMap,
    hR.isProductMap_iff.2 fun _ _ => LinearEquiv.apply_symm_apply _ _,
    fun _ h => LinearMap.ext₂ fun x y =>
      (LinearEquiv.eq_symm_apply _).2 (hR.isProductMap_iff.1 h x y)⟩

end IsCompatible

section Gluing

open TensorProduct

variable {X : OpenClosedFamily α α' n} {Y : OpenClosedFamily β β' n} {Z : OpenClosedFamily γ γ' n}
  {f : C(ExtendedSimplex n × X.carrier, ExtendedSimplex n × Z.carrier)}
  {g : C(ExtendedSimplex n × Y.carrier, ExtendedSimplex n × Z.carrier)}
  {φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
    surfaceLine K d Z.outgoingPart}

/-- The isomorphism of determinant lines takes powers of orientations to powers of the glued
orientation. -/
theorem IsProductIso.endEquiv_eq (hφ : IsProductIso f g φ)
    (h : IsPairGluing (outgoingEnds X) (outgoingEnds Y) (outgoingEnds Z) f g)
    {o : PairOrientation (outgoingEnds X)} {o' : PairOrientation (outgoingEnds Y)}
    {o'' : PairOrientation (outgoingEnds Z)} (H : PairOrientation.IsGlued f g o o' o'')
    {s : surfaceLine K d X.outgoingPart} {s' : surfaceLine K d Y.outgoingPart} {r r' : K}
    (hr : endEquiv X s = r • o.power K d) (hr' : endEquiv Y s' = r' • o'.power K d) :
    endEquiv Z (φ (s' ⊗ₜ s)) = (r' * r) • o''.power K d :=
  (h.isLineProduct_iff H hr hr').1 ((hφ φ).1 rfl s s' _ _ _ (isEndRelative_iff.2 rfl)
    (isEndRelative_iff.2 rfl) (isEndRelative_iff.2 rfl))

variable (φ) in
/-- The image of the tensor product of two sections is a section. -/
theorem mem_detSections
    (h : IsPairGluing (outgoingEnds X) (outgoingEnds Y) (outgoingEnds Z) f g)
    (s' : Y.detSections K d e') (s : X.detSections K d e) :
    φ (s'.1 ⊗ₜ s.1) ∈ Z.detSections K d (e' + e) := by
  intro hz
  by_cases hx : e = d * X.degree
  · have hy : e' ≠ d * Y.degree := fun hy => hz (by
      rw [hx, hy, add_comm, ← mul_add, degree_eq_eulerChar, degree_eq_eulerChar,
        degree_eq_eulerChar, h.eulerChar_eq])
    rw [s'.2 hy, zero_tmul, map_zero]
  · rw [s.2 hx, tmul_zero, map_zero]

end Gluing

theorem isCompatible_isComposite (α β γ : OpenClosedBoundary L) :
    IsCompatible (K := K) (d := d) ((surfaceCategory L).comp α β γ) IsComposite := by
  refine ⟨fun y x => ?_, fun {n e e' y x z} h o' o r' r hy hx => ?_⟩
  · obtain ⟨Z, i, j, h⟩ := exists_isComposite x.1 y.1
    obtain ⟨φ, hφ, -⟩ := existsUnique_isGluing K d h
    let s : Z.detSections K d _ := ⟨_, mem_detSections φ (isPairGluing_composite h) y.2 x.2⟩
    exact ⟨⟨Z, s⟩, i, j, φ, h, hφ, rfl⟩
  · obtain ⟨i, j, φ, h, hφ, hz⟩ := h
    obtain ⟨o'', H⟩ := (isPairGluing_composite h).exists_isGlued o o'
    have key := IsProductIso.endEquiv_eq hφ (isPairGluing_composite h) H hx hy
    exact ⟨o'', (congrArg (endEquiv z.1) hz.symm).trans key,
      (surfaceSystem L).comp_cls ⟨i, j, h, H⟩⟩

theorem isCompatible_isUnion (α α' β β' : OpenClosedBoundary L) :
    IsCompatible (K := K) (d := d) ((surfaceCategory L).union α α' β β') IsUnion := by
  refine ⟨fun x y => ?_, fun {n e e' x y z} h o o' r r' hx hy => ?_⟩
  · obtain ⟨Z, i, j, h⟩ := x.1.exists_isUnion y.1
    obtain ⟨φ, hφ, -⟩ := existsUnique_isUnionIso K d h
    let s : Z.detSections K d _ := ⟨_, mem_detSections φ (isPairGluing_union h) x.2 y.2⟩
    exact ⟨⟨Z, s⟩, i, j, φ, h, hφ, rfl⟩
  · obtain ⟨i, j, φ, h, hφ, hz⟩ := h
    obtain ⟨o'', H⟩ := (isPairGluing_union h).exists_isGlued o' o
    have key := IsProductIso.endEquiv_eq hφ (isPairGluing_union h) H hy hx
    exact ⟨o'', (congrArg (endEquiv z.1) hz.symm).trans key,
      (surfaceSystem L).union_cls ⟨i, j, h, H⟩⟩

variable (K d) in
theorem existsUnique_isProductMap_isComposite (α β γ : OpenClosedBoundary L) :
    ∃! f : SurfaceChains (det K d β γ) →ₗ[K] SurfaceChains (det K d α β) →ₗ[K]
      SurfaceChains (det K d α γ), IsProductMap IsComposite f :=
  (isCompatible_isComposite α β γ).existsUnique_isProductMap

variable (K d) in
theorem existsUnique_isProductMap_isUnion (α α' β β' : OpenClosedBoundary L) :
    ∃! f : SurfaceChains (det K d α α') →ₗ[K] SurfaceChains (det K d β β') →ₗ[K]
      SurfaceChains (det K d (α.union β) (α'.union β')), IsProductMap IsUnion f :=
  (isCompatible_isUnion α α' β β').existsUnique_isProductMap

section Thin

variable {f : BoundaryIso α β} {x : TwistedSimplex (det K d α β) n 0}

/-- An element with a coordinate `1` in the line of a pair without cohomology. -/
theorem eq_power_of_isOne {Z : Type} [TopologicalSpace Z] {C : Set Z} {b : PairOrientation C}
    (hb : b.IsOne) {u : pairLine K d C} {m : ℕ} {x : Basis (Fin m) ℤ _} {y : Basis (Fin m) ℤ _}
    (hu : u.1 m m x y = 1) : u = (1 : K) • b.power K d := by
  obtain ⟨v, w, h⟩ := hb
  obtain rfl : m = 0 := Fin.equiv_iff_eq.1 ⟨x.indexEquiv v⟩
  refine linePower.ext_apply x y (hu.trans (Eq.symm ((one_mul _).trans ?_)))
  rw [Basis.eq_of_apply_eq (b₁ := x) (b₂ := v) finZeroElim,
    Basis.eq_of_apply_eq (b₁ := y) (b₂ := w) finZeroElim]
  exact (congrArg (fun u : ℤˣ => (u ^ d) • (1 : K)) h).trans (by rw [one_zpow, one_smul])

theorem power_eq_one {X : OpenClosedFamily α β n} {o : PairOrientation (outgoingEnds X)}
    (ho : o.IsOne) : ∃ a b, (o.power K d).1 0 0 a b = 1 :=
  ho.imp fun _ => Exists.imp fun _ h =>
    (congrArg (fun u : ℤˣ => (u ^ d) • (1 : K)) h).trans (by rw [one_zpow, one_smul])

theorem inPoint_renumber (Y : OpenClosedFamily β γ n) (b : ExtendedSimplex n) (p : EndPoint α) :
    (renumber f Y).inPoint b p = Y.inPoint b (p.map f) := by
  obtain ⟨k | k, z⟩ := p <;> rfl

open TensorProduct in
/-- Gluing a thin surface with the section `r` multiplies sections by `r`. -/
theorem tmul_eq_smul {S : OpenClosedFamily α β n} {o : PairOrientation (outgoingEnds S)}
    (ho : o.IsOne) {Y : OpenClosedFamily β γ n} {i : ExtendedSimplex n → S.carrier → Y.carrier}
    (h : OpenClosedFamily.IsComposite S Y (renumber f Y) i fun _ => id)
    {φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d S.outgoingPart ≃ₗ[K]
      surfaceLine K d Y.outgoingPart} (hφ : IsGluing h φ) {s : surfaceLine K d S.outgoingPart}
    {r : K} (hr : endEquiv S s = r • o.power K d) (t) : φ (t ⊗ₜ s) = r • t := by
  have b := (nonempty_orientation Y).some
  obtain ⟨r', hb⟩ := exists_eq_smul_power (endEquiv Y t) b
  have hi : IsPairIso (outgoingEnds Y) (outgoingEnds Y) (ContinuousMap.id _) :=
    ⟨.id, Function.surjective_id, fun _ => .rfl⟩
  have H := ((isPairGluing_composite h).isGlued_one_left_iff ho hi.isQuis).2
    (PairOrientation.isPullback_of_eq_id (fun _ => rfl) b)
  refine (endEquiv Y).injective ((IsProductIso.endEquiv_eq hφ (isPairGluing_composite h) H hr
    hb).trans ?_)
  rw [map_smul, hb, smul_smul, mul_comm]
  rfl

/-- Surfaces that only renumber the boundaries of a surface are thin. -/
theorem isThin_of_isComposite_renumber {S : OpenClosedFamily α β n} {Y : OpenClosedFamily β γ n}
    {i : ExtendedSimplex n → S.carrier → Y.carrier}
    (h : OpenClosedFamily.IsComposite S Y (renumber f Y) i fun _ => id) : S.IsThin f := by
  have hf : ∀ b p, S.outPoint b (p.map f) = S.inPoint b p := fun b p => by
    obtain ⟨q, h₁, h₂⟩ := h.eq_iff_exists.1 ((h.incoming p.1 b p.2).symm.trans
      (inPoint_renumber Y b p))
    rwa [Y.inPoint_injective b h₂] at h₁
  refine ⟨hf, fun b y => ?_⟩
  obtain ⟨q, h₁, -⟩ := h.eq_iff_exists.1 (rfl : i b y = id (i b y))
  obtain ⟨p, rfl⟩ := EndPoint.map_surjective f q
  exact ⟨p, (hf b p).symm.trans h₁⟩

/-- The section of a thin simplex has the coordinate `1`. -/
theorem IsThin.eq_power (h : IsThin f x) {o : PairOrientation (outgoingEnds x.1)} (ho : o.IsOne) :
    line x = o.power K d := by
  obtain ⟨⟨Y, b⟩, -⟩ := OrientedFamily.exists_isThin n (.refl β)
  obtain ⟨i, φ, h, hφ, hs⟩ := h _ Y
  obtain ⟨r, hr⟩ := exists_eq_smul_power (line x) o
  have hb : endEquiv Y ((endEquiv Y).symm (b.power K d)) = b.power K d :=
    (endEquiv Y).apply_symm_apply _
  have key := congrArg (endEquiv Y) ((tmul_eq_smul ho h hφ hr _).symm.trans
    (hs ((endEquiv Y).symm (b.power K d))))
  rw [map_smul, hb] at key
  rw [hr, eq_of_smul_power_eq (key.trans (one_smul K _).symm), one_smul]

theorem isThin_iff : IsThin f x ↔ x.1.IsThin f ∧ ∃ a b, (line x).1 0 0 a b = 1 := by
  constructor
  · intro H
    have hx : x.1.IsThin f := by
      obtain ⟨⟨Y, -⟩, -⟩ := OrientedFamily.exists_isThin n (.refl β)
      obtain ⟨_, _, h, -⟩ := H _ Y
      exact isThin_of_isComposite_renumber h
    have ho := PairOrientation.exists_isOne (OrientedFamily.forall_mem_outgoingEnds hx)
    exact ⟨hx, (power_eq_one ho.choose_spec).imp fun a => Exists.imp fun b h =>
      (congrArg (fun t : pairLine K d _ => t.1 0 0 a b) (H.eq_power ho.choose_spec)).trans h⟩
  · rintro ⟨hx, a, b, H⟩ γ Y
    have ho := PairOrientation.exists_isOne (OrientedFamily.forall_mem_outgoingEnds hx)
    have hi := hx.exists_isComposite_left (X := Y) (Z := renumber f Y) (i := fun _ => id) (.refl Y)
      (fun _ => Function.surjective_id) (inPoint_renumber Y) fun _ _ => rfl
    have hφ := (existsUnique_isGluing K d hi.choose_spec).choose_spec.1
    exact ⟨_, _, hi.choose_spec, hφ, fun s => (tmul_eq_smul ho.choose_spec hi.choose_spec hφ
      (eq_power_of_isOne ho.choose_spec H) s).trans (one_smul K s)⟩

variable (K d) in
/-- Families of the thinnest strips and annuli have the section `1`. -/
theorem exists_isThin (n : ℕ) (f : BoundaryIso α β) :
    ∃ x : TwistedSimplex (det K d α β) n 0, IsThin f x := by
  obtain ⟨⟨X, o⟩, h⟩ := OrientedFamily.exists_isThin n f
  obtain ⟨a, b, H⟩ := power_eq_one (K := K) (d := d) h.2
  refine ⟨⟨X, (⟨(endEquiv X).symm (o.power K d), fun hd => absurd (by
    rw [h.degree_eq, mul_zero]) hd⟩ : X.detSections K d 0)⟩, isThin_iff.2 ⟨h.1, a, b, ?_⟩⟩
  exact (congrArg (fun t : pairLine K d _ => t.1 0 0 a b)
    ((endEquiv X).apply_symm_apply (o.power K d))).trans H

theorem toChain_eq_of_isThin (h : IsThin f x) :
    toChain x = chain K d ((surfaceCategory L).strip n f) := by
  obtain ⟨h, a, b, H⟩ := isThin_iff.1 h
  obtain ⟨o, ho⟩ := PairOrientation.exists_isOne (OrientedFamily.forall_mem_outgoingEnds h)
  have hs : (surfaceCategory L).strip n f = OrientedFamily.cls ⟨x.1, o⟩ :=
    (surfaceSystem L).strip_eq (x := ⟨x.1, o⟩) ⟨h, ho⟩
  rw [hs, toChain_eq (eq_power_of_isOne ho H), one_smul]

variable (K d) in
/-- All thinnest strips and annuli of an identification are one chain. -/
theorem existsUnique_isThin (f : BoundaryIso α β) : ∃! v : SurfaceChains (det K d α β),
    ∃ x : TwistedSimplex (det K d α β) 0 0, IsThin f x ∧ surfaceChain x = v := by
  obtain ⟨x, hx⟩ := exists_isThin K d 0 f
  refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (classEquiv K d α β).injective (by
    rw [classEquiv_surfaceChain, classEquiv_surfaceChain, toChain_eq_of_isThin hx,
      toChain_eq_of_isThin hy])

end Thin

end FurtherNotions.OpenClosedModuli
