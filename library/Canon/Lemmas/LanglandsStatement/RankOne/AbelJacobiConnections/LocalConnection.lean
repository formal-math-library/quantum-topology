import Canon.ClassicalLanglands.ConnectionAlong
import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.Connection.DerivativeAlong

/-!
# Connections on an invertible module from their values on generators

Let a connection on the functions of `Z` along `p : Z ⟶ A`, linear over `q : Z ⟶ S`, obey the
Leibniz rule on all functions, as the connection `d` of a product does. A connection along `p` on
an invertible module is given by linear forms `γᵢ` on vector fields with values in functions, one
for each member of a cover with generators `eᵢ`, with the rule `γⱼ r = d r + r γᵢ` for
`eⱼ = r eᵢ` and closed: `γ [P, Q] = d_P (γ Q) - d_Q (γ P)`.

## Main results

* `ClassicalLanglands.exists_connectionAlong_of_generators`: the connection.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {A Z S : Over (Spec (CommRingCat.of k))} {p : Z ⟶ A}
  {q : Z ⟶ S} (C₀ : ConnectionAlong p q (structureModule Z.left))

/-- The connection on functions, as operators on the functions. -/
abbrev functionAct {U : A.left.Opens} {W : Z.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U) :
    vectorFields A U →+ Γ(Z.left, W) →+ Γ(Z.left, W) :=
  C₀.act h

variable {M : Z.left.Modules} {ι : Type w} [Small.{u} ι] (O : ι → Z.left.Opens)
  (hO : ∀ z : Z.left, ∃ i, z ∈ O i) (e : ∀ i, Γ(M, O i)) (he : ∀ i, IsGenerator M (e i))
  (γ : ∀ (i : ι) {U : A.left.Opens} {W : Z.left.Opens}, W ≤ p.left ⁻¹ᵁ U →
    W ≤ O i → vectorFields A U →+ Γ(Z.left, W))

/-- The operator on the sections over a member of the cover. -/
def generatorOp (i : ι) {U : A.left.Opens} {W : Z.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U)
    (hi : W ≤ O i) (P : vectorFields A U) (s : Γ(M, W)) : Γ(M, W) :=
  let r := (Equiv.ofBijective _ (he i W hi)).symm s
  (functionAct C₀ h P r + r * γ i h hi P) • M.res hi (e i)

omit [Small.{u} ι] in
/-- Its value on a multiple of the generator. -/
theorem generatorOp_smul (i : ι) {U : A.left.Opens} {W : Z.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U)
    (hi : W ≤ O i) (P : vectorFields A U) (r : Γ(Z.left, W)) :
    generatorOp C₀ O e he γ i h hi P (r • M.res hi (e i)) =
      (functionAct C₀ h P r + r * γ i h hi P) • M.res hi (e i) := by
  have h' : (Equiv.ofBijective _ (he i W hi)).symm (r • M.res hi (e i)) = r :=
    (Equiv.ofBijective _ (he i W hi)).symm_apply_apply r
  simp only [generatorOp, h']

omit [Small.{u} ι] in
/-- The operator is additive in the section. -/
theorem generatorOp_add_section (i : ι) {U : A.left.Opens} {W : Z.left.Opens}
    (h : W ≤ p.left ⁻¹ᵁ U) (hi : W ≤ O i) (P : vectorFields A U) (s t : Γ(M, W)) :
    generatorOp C₀ O e he γ i h hi P (s + t) =
      generatorOp C₀ O e he γ i h hi P s + generatorOp C₀ O e he γ i h hi P t := by
  obtain ⟨a, rfl⟩ := (he i W hi).2 s
  obtain ⟨c, rfl⟩ := (he i W hi).2 t
  dsimp only
  simp only [← add_smul, generatorOp_smul, map_add]
  congr 1
  ring

omit [Small.{u} ι] in
/-- The operator is additive in the vector field. -/
theorem generatorOp_add_field (i : ι) {U : A.left.Opens} {W : Z.left.Opens}
    (h : W ≤ p.left ⁻¹ᵁ U) (hi : W ≤ O i) (P Q : vectorFields A U) (s : Γ(M, W)) :
    generatorOp C₀ O e he γ i h hi (P + Q) s =
      generatorOp C₀ O e he γ i h hi P s + generatorOp C₀ O e he γ i h hi Q s := by
  obtain ⟨a, rfl⟩ := (he i W hi).2 s
  dsimp only
  simp only [generatorOp_smul, map_add, AddMonoidHom.add_apply, ← add_smul]
  congr 1
  ring

variable (hres : ∀ (i : ι) {U : A.left.Opens} {W W' : Z.left.Opens}
    (h : W ≤ p.left ⁻¹ᵁ U) (hi : W ≤ O i) (l : W' ≤ W) (P : vectorFields A U),
    Z.left.presheaf.map (homOfLE l).op (γ i h hi P) = γ i (l.trans h) (l.trans hi) P)
  (hrestrict : ∀ (i : ι) {U U' : A.left.Opens} {W : Z.left.Opens} (hU : U' ≤ U)
    (h : W ≤ p.left ⁻¹ᵁ U') (hi : W ≤ O i) (P : vectorFields A U),
    γ i h hi (restrictVectorField hU P) = γ i (h.trans fun _ hz => hU hz) hi P)
  (hsmul : ∀ (i : ι) {U : A.left.Opens} {W : Z.left.Opens}
    (h : W ≤ p.left ⁻¹ᵁ U) (hi : W ≤ O i) (a : Γ(A.left, U)) (P : vectorFields A U),
    γ i h hi (a • P) = pullSection p h a * γ i h hi P)
  (hchange : ∀ (i j : ι) {U : A.left.Opens} {W : Z.left.Opens}
    (h : W ≤ p.left ⁻¹ᵁ U) (hi : W ≤ O i) (hj : W ≤ O j) (r : Γ(Z.left, W)),
    M.res hj (e j) = r • M.res hi (e i) → ∀ P : vectorFields A U,
      γ j h hj P * r = functionAct C₀ h P r + r * γ i h hi P)
  (hlie : ∀ (i : ι) {U : A.left.Opens} {W : Z.left.Opens}
    (h : W ≤ p.left ⁻¹ᵁ U) (hi : W ≤ O i) (P Q : vectorFields A U),
    γ i h hi ⁅P, Q⁆ = functionAct C₀ h P (γ i h hi Q) - functionAct C₀ h Q (γ i h hi P))
  (hleibniz : ∀ (U : A.left.Opens) (W : Z.left.Opens) (h : W ≤ p.left ⁻¹ᵁ U)
    (P : vectorFields A U) (r r' : Γ(Z.left, W)),
    functionAct C₀ h P (r * r') = functionAct C₀ h P r * r' + r * functionAct C₀ h P r')

omit [Small.{u} ι] in
include hres in
/-- The operators commute with restriction. -/
theorem res_generatorOp (i : ι) {U : A.left.Opens} {W W' : Z.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U)
    (hi : W ≤ O i) (l : W' ≤ W) (P : vectorFields A U) (s : Γ(M, W)) :
    M.res l (generatorOp C₀ O e he γ i h hi P s) =
      generatorOp C₀ O e he γ i (l.trans h) (l.trans hi) P (M.res l s) := by
  obtain ⟨r, rfl⟩ := (he i W hi).2 s
  dsimp only
  simp only [generatorOp_smul, res_smul, res_res, map_add, _root_.map_mul, hres i h hi l P]
  congr 2
  exact C₀.act_map h l P r

omit [Small.{u} ι] in
include hchange hleibniz in
/-- The operators agree on overlaps. -/
theorem generatorOp_eq (i j : ι) {U : A.left.Opens} {W : Z.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U)
    (hi : W ≤ O i) (hj : W ≤ O j) (P : vectorFields A U) (s : Γ(M, W)) :
    generatorOp C₀ O e he γ i h hi P s = generatorOp C₀ O e he γ j h hj P s := by
  obtain ⟨r, hr⟩ := (he i W hi).2 (M.res hj (e j))
  have hc := hchange i j h hi hj r hr.symm P
  obtain ⟨t, rfl⟩ := (he j W hj).2 s
  dsimp only at hr ⊢
  simp only [generatorOp_smul]
  simp only [← hr, smul_smul, generatorOp_smul, hleibniz]
  congr 1
  linear_combination -t * hc

include hres hchange hleibniz hO in
/-- The operators glue. -/
theorem exists_generatorAct : ∃ act : ∀ {U : A.left.Opens} {W : Z.left.Opens},
    W ≤ p.left ⁻¹ᵁ U → vectorFields A U →+ Γ(M, W) →+ Γ(M, W),
    ∀ (i : ι) {U : A.left.Opens} {W W' : Z.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U) (l : W' ≤ W)
      (hi : W' ≤ O i) (P : vectorFields A U) (s : Γ(M, W)),
      M.res l (act h P s) = generatorOp C₀ O e he γ i (l.trans h) hi P (M.res l s) := by
  have hop_res := fun i {U W W'} => res_generatorOp C₀ O e he γ hres i (U := U) (W := W) (W' := W')
  have hop_eq := fun i j {U W} => generatorOp_eq C₀ O e he γ hchange hleibniz i j (U := U) (W := W)
  have hex : ∀ (U : A.left.Opens) (W : Z.left.Opens) (h : W ≤ p.left ⁻¹ᵁ U) (P : vectorFields A U)
      (s : Γ(M, W)), ∃ t : Γ(M, W), ∀ i, M.res (inf_le_left : W ⊓ O i ≤ W) t =
        generatorOp C₀ O e he γ i (inf_le_left.trans h) inf_le_right P (M.res inf_le_left s) :=
    fun U W h P s => by
    refine (TopCat.Sheaf.existsUnique_gluing' ⟨M.presheaf, M.isSheaf⟩ (fun i => W ⊓ O i) W
      (fun i => homOfLE inf_le_left)
      (fun x hx => Opens.mem_iSup.2 ((hO x).imp fun _ hi => ⟨hx, hi⟩))
      (fun i => generatorOp C₀ O e he γ i (inf_le_left.trans h) inf_le_right P
        (M.res inf_le_left s)) fun i j => ?_).exists
    change M.res inf_le_left (generatorOp C₀ O e he γ i _ _ _ _) =
      M.res inf_le_right (generatorOp C₀ O e he γ j _ _ _ _)
    simp only [hop_res, res_res]
    exact hop_eq _ _ _ _ _ _ _
  choose F hF using hex
  have hFi : ∀ (i : ι) {U : A.left.Opens} {W W' : Z.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U)
      (l : W' ≤ W) (hi : W' ≤ O i) (P : vectorFields A U) (s : Γ(M, W)),
      M.res l (F U W h P s) = generatorOp C₀ O e he γ i (l.trans h) hi P (M.res l s) :=
    fun i {U W W'} h l hi P s => eq_of_res_inf_eq hO fun j => by
      have e₁ := congrArg (M.res (inf_le_inf_right _ l : W' ⊓ O j ≤ W ⊓ O j)) (hF U W h P s j)
      simp only [hop_res, res_res] at e₁
      simp only [hop_res, res_res]
      exact e₁.trans (hop_eq j i _ _ _ _ _)
  have hext : ∀ {W : Z.left.Opens} {s t : Γ(M, W)},
      (∀ (i : ι) (W' : Z.left.Opens) (l : W' ≤ W), W' ≤ O i → M.res l s = M.res l t) → s = t :=
    fun {W s t} h => eq_of_res_inf_eq hO fun i => h i _ inf_le_left inf_le_right
  refine ⟨fun {U W} h => AddMonoidHom.mk' (fun P => AddMonoidHom.mk' (F U W h P) fun s t =>
    hext fun i W' l hi => ?_) fun P Q => AddMonoidHom.ext fun s => hext fun i W' l hi => ?_,
    fun i {U W W'} h l hi P s => hFi i h l hi P s⟩
  · refine (hFi i h l hi P (s + t)).trans (Eq.trans ?_ ((res_add l _ _).trans
      (congrArg₂ (· + ·) (hFi i h l hi P s) (hFi i h l hi P t))).symm)
    rw [res_add l s t]
    exact generatorOp_add_section C₀ O e he γ i (l.trans h) hi P _ _
  · refine (hFi i h l hi (P + Q) s).trans (Eq.trans ?_ ((res_add l _ _).trans
      (congrArg₂ (· + ·) (hFi i h l hi P s) (hFi i h l hi Q s))).symm)
    exact generatorOp_add_field C₀ O e he γ i (l.trans h) hi P Q _

omit [Small.{u} ι] in
/-- The connection on functions is linear over the functions of `A` in the vector field. -/
theorem functionAct_smul {U : A.left.Opens} {W : Z.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U)
    (a : Γ(A.left, U)) (P : vectorFields A U) (c : Γ(Z.left, W)) :
    functionAct C₀ h (a • P) c = pullSection p h a * functionAct C₀ h P c :=
  C₀.act_smul h a P c

omit [Small.{u} ι] in
/-- The Leibniz rule of the connection on functions for the functions of `A`. -/
theorem functionAct_pullSection_mul {U : A.left.Opens} {W : Z.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U)
    (a : Γ(A.left, U)) (P : vectorFields A U) (c : Γ(Z.left, W)) :
    functionAct C₀ h P (pullSection p h a * c) =
      pullSection p h (vectorFieldApply P a) * c + pullSection p h a * functionAct C₀ h P c :=
  C₀.act_leibniz h a P c

omit [Small.{u} ι] in
/-- The connection on functions is linear over the functions of `S`. -/
theorem functionAct_const_mul {U : A.left.Opens} {W : Z.left.Opens} {R : S.left.Opens}
    (h : W ≤ p.left ⁻¹ᵁ U) (hR : W ≤ q.left ⁻¹ᵁ R) (a : Γ(S.left, R)) (P : vectorFields A U)
    (c : Γ(Z.left, W)) :
    functionAct C₀ h P (pullSection q hR a * c) = pullSection q hR a * functionAct C₀ h P c :=
  C₀.act_const h hR a P c

omit [Small.{u} ι] in
/-- The connection on functions has curvature zero. -/
theorem functionAct_lie {U : A.left.Opens} {W : Z.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U)
    (P Q : vectorFields A U) (c : Γ(Z.left, W)) :
    functionAct C₀ h ⁅P, Q⁆ c =
      functionAct C₀ h P (functionAct C₀ h Q c) - functionAct C₀ h Q (functionAct C₀ h P c) :=
  C₀.act_lie h P Q c

omit [Small.{u} ι] in
include hsmul in
/-- The operator is linear over the functions of `A` in the vector field. -/
theorem generatorOp_smul_field (i : ι) {U : A.left.Opens} {W : Z.left.Opens}
    (h : W ≤ p.left ⁻¹ᵁ U) (hi : W ≤ O i) (a : Γ(A.left, U)) (P : vectorFields A U)
    (s : Γ(M, W)) :
    generatorOp C₀ O e he γ i h hi (a • P) s =
      pullSection p h a • generatorOp C₀ O e he γ i h hi P s := by
  obtain ⟨c, rfl⟩ := (he i W hi).2 s
  dsimp only
  simp only [generatorOp_smul, hsmul i h hi a P, smul_smul]
  refine congrArg (· • M.res hi (e i)) ?_
  exact (congrArg (· + _) (functionAct_smul C₀ h a P c)).trans (by ring)

omit [Small.{u} ι] in
/-- The operator obeys the Leibniz rule for the functions of `A`. -/
theorem generatorOp_leibniz (i : ι) {U : A.left.Opens} {W : Z.left.Opens}
    (h : W ≤ p.left ⁻¹ᵁ U) (hi : W ≤ O i) (a : Γ(A.left, U)) (P : vectorFields A U)
    (s : Γ(M, W)) :
    generatorOp C₀ O e he γ i h hi P (pullSection p h a • s) =
      pullSection p h (vectorFieldApply P a) • s +
        pullSection p h a • generatorOp C₀ O e he γ i h hi P s := by
  obtain ⟨c, rfl⟩ := (he i W hi).2 s
  dsimp only
  simp only [smul_smul, generatorOp_smul, ← add_smul]
  refine congrArg (· • M.res hi (e i)) ?_
  exact (congrArg (· + _) (functionAct_pullSection_mul C₀ h a P c)).trans (by ring)

omit [Small.{u} ι] in
/-- The operator is linear over the functions of `S`. -/
theorem generatorOp_const (i : ι) {U : A.left.Opens} {W : Z.left.Opens} {R : S.left.Opens}
    (h : W ≤ p.left ⁻¹ᵁ U) (hR : W ≤ q.left ⁻¹ᵁ R) (hi : W ≤ O i) (a : Γ(S.left, R))
    (P : vectorFields A U) (s : Γ(M, W)) :
    generatorOp C₀ O e he γ i h hi P (pullSection q hR a • s) =
      pullSection q hR a • generatorOp C₀ O e he γ i h hi P s := by
  obtain ⟨c, rfl⟩ := (he i W hi).2 s
  dsimp only
  simp only [smul_smul, generatorOp_smul]
  refine congrArg (· • M.res hi (e i)) ?_
  exact (congrArg (· + _) (functionAct_const_mul C₀ h hR a P c)).trans (by ring)

/-- The identity between the curvature of `r + c * g` and the closedness of `g`. -/
private theorem curvature_identity {R : Type u} [CommRing R] (a b c u v x y g g' : R) :
    (a - b) + c * (u - v) =
      (a + (x * g' + c * u) + (y + c * g') * g) - (b + (y * g + c * v) + (x + c * g) * g') := by
  ring

omit [Small.{u} ι] in
include hlie hleibniz in
/-- The curvature of the operator vanishes. -/
theorem generatorOp_lie (i : ι) {U : A.left.Opens} {W : Z.left.Opens}
    (h : W ≤ p.left ⁻¹ᵁ U) (hi : W ≤ O i) (P Q : vectorFields A U) (s : Γ(M, W)) :
    generatorOp C₀ O e he γ i h hi ⁅P, Q⁆ s =
      generatorOp C₀ O e he γ i h hi P (generatorOp C₀ O e he γ i h hi Q s) -
        generatorOp C₀ O e he γ i h hi Q (generatorOp C₀ O e he γ i h hi P s) := by
  obtain ⟨c, rfl⟩ := (he i W hi).2 s
  dsimp only
  simp only [generatorOp_smul]
  simp only [← sub_smul]
  refine congrArg (· • M.res hi (e i)) ?_
  refine (congrArg₂ (fun x y => x + c * y) (functionAct_lie C₀ h P Q c) (hlie i h hi P Q)).trans ?_
  simp only [map_add, hleibniz]
  exact curvature_identity (R := Γ(Z.left, W)) _ _ _ _ _ _ _ _ _

omit [Small.{u} ι] in
include hrestrict in
/-- The operator commutes with restriction of vector fields. -/
theorem generatorOp_restrict (i : ι) {U U' : A.left.Opens} {W : Z.left.Opens} (hU : U' ≤ U)
    (h : W ≤ p.left ⁻¹ᵁ U') (hi : W ≤ O i) (P : vectorFields A U) (s : Γ(M, W)) :
    generatorOp C₀ O e he γ i h hi (restrictVectorField hU P) s =
      generatorOp C₀ O e he γ i (h.trans fun _ hz => hU hz) hi P s := by
  obtain ⟨c, rfl⟩ := (he i W hi).2 s
  dsimp only
  simp only [generatorOp_smul, hrestrict i hU h hi P]
  exact congrArg (· • M.res hi (e i)) (congrArg (· + _) (C₀.act_restrict hU h P c))

include hO in
/-- Sections are determined inside the members of the cover. -/
theorem eq_of_res_eq_cover {W : Z.left.Opens} {s t : Γ(M, W)}
    (h : ∀ (i : ι) (W' : Z.left.Opens) (l : W' ≤ W), W' ≤ O i → M.res l s = M.res l t) : s = t :=
  eq_of_res_inf_eq hO fun i => h i _ inf_le_left inf_le_right

omit [Small.{u} ι] in
/-- Restriction commutes with the action of pulled-back functions. -/
theorem res_pullSection_smul {Y : Over (Spec (CommRingCat.of k))} (g : Z ⟶ Y) {U : Y.left.Opens}
    {V V' : Z.left.Opens} (h : V ≤ g.left ⁻¹ᵁ U) (l : V' ≤ V) (a : Γ(Y.left, U)) (s : Γ(M, V)) :
    M.res l (pullSection g h a • s) = pullSection g (l.trans h) a • M.res l s :=
  (res_smul l _ s).trans (congrArg (· • M.res l s)
    (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map g.left h (homOfLE l).op) a))

omit [Small.{u} ι] in
/-- Restriction commutes with subtraction. -/
theorem res_sub {V V' : Z.left.Opens} (l : V' ≤ V) (x y : Γ(M, V)) :
    M.res l (x - y) = M.res l x - M.res l y :=
  map_sub (M.presheaf.map (homOfLE l).op).hom x y

section act

variable (act : ∀ {U : A.left.Opens} {W : Z.left.Opens},
    W ≤ p.left ⁻¹ᵁ U → vectorFields A U →+ Γ(M, W) →+ Γ(M, W))
  (hact : ∀ (i : ι) {U : A.left.Opens} {W W' : Z.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U) (l : W' ≤ W)
    (hi : W' ≤ O i) (P : vectorFields A U) (s : Γ(M, W)),
    M.res l (act h P s) = generatorOp C₀ O e he γ i (l.trans h) hi P (M.res l s))

include hO hact in
/-- The glued operators commute with restriction. -/
theorem generatorAct_map {U : A.left.Opens} {V V' : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U)
    (l : V' ≤ V) (P : vectorFields A U) (s : Γ(M, V)) :
    M.res l (act h P s) = act (l.trans h) P (M.res l s) :=
  eq_of_res_eq_cover O hO fun i _ l' hi =>
    (res_res l l' (act h P s)).trans ((hact i h (l'.trans l) hi P s).trans
      ((congrArg (generatorOp C₀ O e he γ i ((l'.trans l).trans h) hi P) (res_res l l' s).symm).trans
        (hact i (l.trans h) l' hi P (M.res l s)).symm))

include hO hact hrestrict in
/-- The glued operators commute with restriction of vector fields. -/
theorem generatorAct_restrict {U U' : A.left.Opens} {V : Z.left.Opens} (hU : U' ≤ U)
    (h : V ≤ p.left ⁻¹ᵁ U') (P : vectorFields A U) (s : Γ(M, V)) :
    act h (restrictVectorField hU P) s = act (h.trans fun _ hz => hU hz) P s :=
  eq_of_res_eq_cover O hO fun i _ l hi =>
    (hact i h l hi (restrictVectorField hU P) s).trans
      ((generatorOp_restrict C₀ O e he γ hrestrict i hU (l.trans h) hi P (M.res l s)).trans
        (hact i (h.trans fun _ hz => hU hz) l hi P s).symm)

include hO hact hsmul in
/-- The glued operators are linear over the functions of `A` in the vector field. -/
theorem generatorAct_smul {U : A.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U)
    (a : Γ(A.left, U)) (P : vectorFields A U) (s : Γ(M, V)) :
    act h (a • P) s = pullSection p h a • act h P s :=
  eq_of_res_eq_cover O hO fun i _ l hi => (hact i h l hi (a • P) s).trans
    ((generatorOp_smul_field C₀ O e he γ hsmul i (l.trans h) hi a P (M.res l s)).trans
      ((congrArg (pullSection p (l.trans h) a • ·) (hact i h l hi P s).symm).trans
        (res_pullSection_smul p h l a (act h P s)).symm))

include hO hact in
/-- The glued operators obey the Leibniz rule. -/
theorem generatorAct_leibniz {U : A.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U)
    (a : Γ(A.left, U)) (P : vectorFields A U) (s : Γ(M, V)) :
    act h P (pullSection p h a • s) =
      pullSection p h (vectorFieldApply P a) • s + pullSection p h a • act h P s :=
  eq_of_res_eq_cover O hO fun i _ l hi => (hact i h l hi P (pullSection p h a • s)).trans
    ((congrArg (generatorOp C₀ O e he γ i (l.trans h) hi P) (res_pullSection_smul p h l a s)).trans
      ((generatorOp_leibniz C₀ O e he γ i (l.trans h) hi a P (M.res l s)).trans
        ((congrArg₂ (· + ·) (res_pullSection_smul p h l (vectorFieldApply P a) s).symm
          ((congrArg (pullSection p (l.trans h) a • ·) (hact i h l hi P s).symm).trans
            (res_pullSection_smul p h l a (act h P s)).symm)).trans
          (res_add l (pullSection p h (vectorFieldApply P a) • s)
            (pullSection p h a • act h P s)).symm)))

include hO hact in
/-- The glued operators are linear over the functions of `S`. -/
theorem generatorAct_const {U : A.left.Opens} {V : Z.left.Opens} {R : S.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U) (hR : V ≤ q.left ⁻¹ᵁ R) (a : Γ(S.left, R)) (P : vectorFields A U)
    (s : Γ(M, V)) :
    act h P (pullSection q hR a • s) = pullSection q hR a • act h P s :=
  eq_of_res_eq_cover O hO fun i _ l hi => (hact i h l hi P (pullSection q hR a • s)).trans
    ((congrArg (generatorOp C₀ O e he γ i (l.trans h) hi P) (res_pullSection_smul q hR l a s)).trans
      ((generatorOp_const C₀ O e he γ i (l.trans h) (l.trans hR) hi a P (M.res l s)).trans
        ((congrArg (pullSection q (l.trans hR) a • ·) (hact i h l hi P s).symm).trans
          (res_pullSection_smul q hR l a (act h P s)).symm)))

include hO hact hlie hleibniz in
/-- The glued operators have curvature zero. -/
theorem generatorAct_lie {U : A.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U)
    (P Q : vectorFields A U) (s : Γ(M, V)) :
    act h ⁅P, Q⁆ s = act h P (act h Q s) - act h Q (act h P s) :=
  eq_of_res_eq_cover O hO fun i _ l hi => (hact i h l hi ⁅P, Q⁆ s).trans
    ((generatorOp_lie C₀ O e he γ hlie hleibniz i (l.trans h) hi P Q (M.res l s)).trans
      ((congrArg₂ (· - ·)
        ((congrArg (generatorOp C₀ O e he γ i (l.trans h) hi P) (hact i h l hi Q s).symm).trans
          (hact i h l hi P (act h Q s)).symm)
        ((congrArg (generatorOp C₀ O e he γ i (l.trans h) hi Q) (hact i h l hi P s).symm).trans
          (hact i h l hi Q (act h P s)).symm)).trans
        (res_sub l (act h P (act h Q s)) (act h Q (act h P s))).symm))

omit [Small.{u} ι] in
include hact in
/-- The glued operators on a multiple of a generator. -/
theorem generatorAct_generator (i : ι) {U : A.left.Opens} {W : Z.left.Opens}
    (h : W ≤ p.left ⁻¹ᵁ U) (hi : W ≤ O i) (P : vectorFields A U) (r : Γ(Z.left, W)) :
    act h P (r • M.res hi (e i)) = (functionAct C₀ h P r + r * γ i h hi P) • M.res hi (e i) :=
  (res_self (act h P (r • M.res hi (e i)))).symm.trans
    ((hact i h le_rfl hi P (r • M.res hi (e i))).trans
      ((congrArg (generatorOp C₀ O e he γ i h hi P) (res_self (r • M.res hi (e i)))).trans
        (generatorOp_smul C₀ O e he γ i h hi P r)))

end act

include hO he hres hrestrict hsmul hchange hlie hleibniz in
/-- **A connection from its values on generators.** -/
theorem exists_connectionAlong_of_generators :
    ∃ C : ConnectionAlong p q M,
      ∀ (i : ι) {U : A.left.Opens} {W : Z.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U)
        (hi : W ≤ O i) (P : vectorFields A U) (r : Γ(Z.left, W)),
        C.act h P (r • M.res hi (e i)) =
          (functionAct C₀ h P r + r * γ i h hi P) • M.res hi (e i) :=
  (exists_generatorAct C₀ O hO e he γ hres hchange hleibniz).elim fun act hact =>
    ⟨{ isPullback := C₀.isPullback
       act := act
       act_map := generatorAct_map C₀ O hO e he γ act hact
       act_restrict := generatorAct_restrict C₀ O hO e he γ hrestrict act hact
       act_smul := generatorAct_smul C₀ O hO e he γ hsmul act hact
       act_leibniz := generatorAct_leibniz C₀ O hO e he γ act hact
       act_const := generatorAct_const C₀ O hO e he γ act hact
       act_lie := generatorAct_lie C₀ O hO e he γ hlie hleibniz act hact },
      generatorAct_generator C₀ O e he γ act hact⟩

end ClassicalLanglands

end
