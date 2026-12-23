import Canon.LanglandsStatement.SquareRootGerbe
import Canon.Lemmas.DerivedGeometry.Covectors.Deformations
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Covectors of the gerbe of square roots

The gerbe of square roots of a line is étale over the prestack: a root at a point over a field
extends to a deformation of the point, and two such extensions are isomorphic.  So the covectors of
the gerbe are those of the prestack.

## Main results

* `LanglandsStatement.exists_covector_point`: a covector of the gerbe comes from the prestack.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace LanglandsStatement

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {L : StackLine X}

private theorem map_comp_hom {a b c : X.obj} (i : a ⟶ b) (j : b ⟶ c) (y : X.p.obj a) :
    (X.p.map (i ≫ j)).hom y = (X.p.map j).hom ((X.p.map i).hom y) := by
  rw [Functor.map_comp]
  rfl

private theorem smul_symm_one {T N : Type*} [CommRing T] [AddCommGroup N] [Module T N]
    (g : N ≃ₗ[T] T) (y : N) : g y • g.symm 1 = y := by
  rw [← map_smul, smul_eq_mul, mul_one, g.symm_apply_apply]

section Thickening

variable {T F : Type u} [CommRing T] [CommRing F] {q : T →+* F} (hF : IsField F)
  (hq : Function.Surjective q) (hz : ∀ a b, q a = 0 → q b = 0 → a * b = 0)

include hF hq hz

private theorem isUnit_of_ne_zero {a : T} (ha : q a ≠ 0) : IsUnit a := by
  obtain ⟨b, hb⟩ := hF.mul_inv_cancel ha
  obtain ⟨b, rfl⟩ := hq b
  have h : q (a * b - 1) = 0 := by simp [hb]
  exact IsUnit.of_mul_eq_one (b * (2 - a * b)) (by linear_combination -hz _ _ h h)

/-- An element of an invertible module over a field lifts to a generator over a thickening. -/
private theorem exists_generator {N N₀ : Type u} [AddCommGroup N] [Module T N]
    [Module.Invertible T N] [AddCommGroup N₀] [Module F N₀] {f : N →+ N₀}
    (hf : ∀ r x, f (r • x) = q r • f x) (hs : Submodule.span F (Set.range f) = ⊤) {e : N₀}
    (he : e ≠ 0) : ∃ g : N ≃ₗ[T] T, f (g.symm 1) = e := by
  have := hF.nontrivial
  have h0 : IsLocalRing F := by
    let _ := hF.toField
    infer_instance
  have h1 : IsLocalHom q := ⟨fun a ha => isUnit_of_ne_zero hF hq hz ha.ne_zero⟩
  have h2 : IsLocalRing T := q.domain_isLocalRing
  obtain ⟨g⟩ := Module.Invertible.free_iff_linearEquiv.1 (inferInstance : Module.Free T N)
  have h3 : Submodule.span F (Set.range f) ≤ Submodule.span F {f (g.symm 1)} := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨q (g y), by rw [← hf, smul_symm_one]⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h3 (hs ▸ Submodule.mem_top : e ∈ _))
  obtain ⟨t, rfl⟩ := hq c
  have h4 : q t ≠ 0 := fun h => he (by rw [← hc, h, zero_smul])
  obtain ⟨t, rfl⟩ := isUnit_of_ne_zero hF hq hz h4
  refine ⟨g.trans (LinearEquiv.smulOfUnit t⁻¹), ?_⟩
  rw [← hc, ← hf, ← map_smul]
  congr 1

end Thickening

private theorem square_eq_smul {v : SquareRootPoint L}
    (g : v.root ≃ₗ[X.p.obj v.point] X.p.obj v.point) (y y' : v.root) :
    v.square y y' = (g y * g y') • v.square (g.symm 1) (g.symm 1) := by
  conv_lhs => rw [← smul_symm_one g y, ← smul_symm_one g y']
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

/-- The square of a generator of a root generates the line. -/
private theorem exists_smul_square_eq {v : SquareRootPoint L}
    (g : v.root ≃ₗ[X.p.obj v.point] X.p.obj v.point) (z : L.module v.point) :
    ∃ a : X.p.obj v.point, a • v.square (g.symm 1) (g.symm 1) = z := by
  obtain ⟨w, rfl⟩ := v.square_surjective z
  induction w with
  | zero => exact ⟨0, by simp⟩
  | tmul y y' => exact ⟨g y * g y', (square_eq_smul g y y').symm⟩
  | add w w' hw hw' =>
    obtain ⟨a, ha⟩ := hw
    obtain ⟨a', ha'⟩ := hw'
    exact ⟨a + a', by rw [add_smul, ha, ha', map_add]⟩

private theorem square_ne_zero {x : SquareRootPoint L} (hx : IsField (X.p.obj x.point))
    (g : x.root ≃ₗ[X.p.obj x.point] X.p.obj x.point) : x.square (g.symm 1) (g.symm 1) ≠ 0 := by
  have := hx.nontrivial
  have h0 : IsLocalRing (X.p.obj x.point) := by
    let _ := hx.toField
    infer_instance
  obtain ⟨g'⟩ := Module.Invertible.free_iff_linearEquiv.1
    (inferInstance : Module.Free (X.p.obj x.point) (L.module x.point))
  obtain ⟨a, ha⟩ := exists_smul_square_eq g (g'.symm 1)
  intro h
  rw [h, smul_zero] at ha
  exact one_ne_zero (g'.symm.map_eq_zero_iff.1 ha.symm)

/-- Tangent vectors of points of the prestack lift to points of the gerbe. -/
private theorem exists_lifts {x : SquareRootPoint L} (hx : IsField (X.p.obj x.point)) {w : X.obj}
    (g : w ⟶ x.point) : ∃ (v : SquareRootPoint L) (h : v ⟶ x) (m : w ⟶ v.point), m ≫ h.point = g ∧
      ∀ D : tangentVectors (X.p.map g).hom, ∃ E : tangentVectors (X.p.map h.point).hom,
        ∀ a, E.1 ((X.p.map m).hom a) = D.1 a := by
  obtain ⟨w', n, h', e, hn, he, hh⟩ := exists_deformation g id
  have := hx.nontrivial
  have h0 : IsLocalRing (X.p.obj x.point) := by
    let _ := hx.toField
    infer_instance
  obtain ⟨g₀⟩ := Module.Invertible.free_iff_linearEquiv.1
    (inferInstance : Module.Free (X.p.obj x.point) x.root)
  let q : X.p.obj w' →+* X.p.obj x.point := (X.p.map h').hom.toRingHom
  obtain ⟨g₁, hg₁⟩ := exists_generator (q := q) hx (surjective_of_eq_fst hh)
    (fun a b => mul_eq_zero_of_eq_fst hh) (L.map_smul h') (L.span_range_map h')
    (square_ne_zero hx g₀)
  let v : SquareRootPoint L :=
    { point := w'
      root := ModuleCat.of _ (X.p.obj w')
      invertible := inferInstanceAs (Module.Invertible _ (X.p.obj w'))
      square := (LinearMap.mul (X.p.obj w') (X.p.obj w')).compr₂ g₁.symm.toLinearMap
      square_surjective := fun z => ⟨g₁ z ⊗ₜ 1, by simp⟩ }
  let h : v ⟶ x :=
    { point := h'
      root := AddMonoidHom.mk' (fun a : X.p.obj w' => q a • g₀.symm 1) fun a b => by
        rw [map_add, add_smul]
      root_smul := fun r a => by
        change q (r * a) • g₀.symm 1 = q r • q a • g₀.symm 1
        rw [map_mul, mul_smul]
      span_range_root := by
        refine Submodule.eq_top_iff'.2 fun y => ?_
        rw [← smul_symm_one g₀ y]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1 : X.p.obj w'), ?_⟩)
        change q 1 • g₀.symm 1 = _
        rw [map_one, one_smul]
      map_square := fun a b => by
        change L.map h' (g₁.symm (a * b)) = x.square (q a • g₀.symm 1) (q b • g₀.symm 1)
        have h1 (a : X.p.obj w') (z) : L.map h' (a • z) = q a • L.map h' z := L.map_smul h' a z
        rw [← smul_symm_one g₁ (g₁.symm _), h1, hg₁, g₁.apply_symm_apply, map_smul, map_smul,
          LinearMap.smul_apply, smul_smul, map_mul, mul_comm] }
  refine ⟨v, h, n, hn, fun D => ?_⟩
  obtain ⟨E, hE⟩ := exists_tangentVector_eq_snd hh D
  exact ⟨E, fun a => by rw [hE, he]; simp⟩

variable [CharZero k]

/-- **Roots are rigid**: maps of points over thickenings of a field lift to the gerbe. -/
private theorem exists_hom {v v' x : SquareRootPoint L} (hx : IsField (X.p.obj x.point)) (h : v ⟶ x)
    (h' : v' ⟶ x) {α : v.point ⟶ v'.point} (hα : α ≫ h'.point = h.point)
    (hs : Function.Surjective (X.p.map h.point).hom)
    (hz : ∀ a b, (X.p.map h.point).hom a = 0 → (X.p.map h.point).hom b = 0 → a * b = 0)
    (hs' : Function.Surjective (X.p.map h'.point).hom)
    (hz' : ∀ a b, (X.p.map h'.point).hom a = 0 → (X.p.map h'.point).hom b = 0 → a * b = 0) :
    ∃ β : v ⟶ v', β.point = α ∧ β ≫ h' = h := by
  let q : X.p.obj v.point →+* X.p.obj x.point := (X.p.map h.point).hom.toRingHom
  let q' : X.p.obj v'.point →+* X.p.obj x.point := (X.p.map h'.point).hom.toRingHom
  let A : X.p.obj v.point →+* X.p.obj v'.point := (X.p.map α).hom.toRingHom
  have hA (a) : q' (A a) = q a := by
    change _ = (X.p.map h.point).hom a
    rw [← hα, map_comp_hom]
    rfl
  have := hx.nontrivial
  have h0 : IsLocalRing (X.p.obj x.point) := by
    let _ := hx.toField
    infer_instance
  obtain ⟨g₀⟩ := Module.Invertible.free_iff_linearEquiv.1
    (inferInstance : Module.Free (X.p.obj x.point) x.root)
  set e := g₀.symm 1 with he
  have he0 : e ≠ 0 := by simp [he]
  obtain ⟨g, hg⟩ := exists_generator (q := q) hx hs hz h.root_smul h.span_range_root he0
  obtain ⟨g', hg'⟩ := exists_generator (q := q') hx hs' hz' h'.root_smul h'.span_range_root he0
  obtain ⟨u, hu⟩ := exists_smul_square_eq g' (L.map α (v.square (g.symm 1) (g.symm 1)))
  have hu1 : q' u = 1 := by
    have h1 : q' u • x.square e e = x.square e e := by
      have h2 := congrArg (L.map h'.point) hu
      rw [L.map_smul, h'.map_square, ← L.map_comp, hα, h.map_square, hg, hg'] at h2
      exact h2
    by_contra h2
    obtain ⟨c, hc⟩ := hx.mul_inv_cancel (sub_ne_zero.2 h2)
    have h3 : x.square e e = 0 := by
      rw [← one_smul (X.p.obj x.point) (x.square e e), ← hc, mul_comm, mul_smul, sub_smul, h1,
        one_smul, sub_self, smul_zero]
    exact square_ne_zero hx g₀ h3
  have hu2 : (u - 1) * (u - 1) = 0 := by
    have h1 : q' (u - 1) = 0 := by rw [map_sub, hu1, map_one, sub_self]
    exact hz' _ _ h1 h1
  let i : X.p.obj v'.point := algebraMap k _ 2⁻¹
  have hi : 2 * i = 1 := by
    rw [← map_ofNat (algebraMap k (X.p.obj v'.point)) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero,
      map_one]
  let s := 1 + i * (u - 1)
  have hsu : s * s = u := by linear_combination (u - 1) * hi + i ^ 2 * hu2
  have hs1 : q' s = 1 := by simp [s, hu1]
  let β : v ⟶ v' :=
    { point := α
      root := AddMonoidHom.mk' (fun y => (A (g y) * s) • g'.symm 1) fun y y' => by
        rw [map_add, map_add, add_mul, add_smul]
      root_smul := fun r y => by
        change (A (g (r • y)) * s) • g'.symm 1 = A r • (A (g y) * s) • g'.symm 1
        rw [map_smul, smul_eq_mul, map_mul, mul_assoc, mul_smul]
      span_range_root := by
        obtain ⟨t, ht⟩ := isUnit_of_ne_zero hx hs' hz' (a := s) (by
          change q' s ≠ 0
          rw [hs1]
          exact one_ne_zero)
        refine Submodule.eq_top_iff'.2 fun y => ?_
        have h1 : y = (g' y * ↑t⁻¹) • (A (g (g.symm 1)) * s) • g'.symm 1 := by
          rw [g.apply_symm_apply, map_one, one_mul, smul_smul, mul_assoc, ← ht, Units.inv_mul,
            mul_one, smul_symm_one]
        rw [h1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g.symm 1, rfl⟩)
      map_square := fun y y' => by
        change _ = v'.square ((A (g y) * s) • g'.symm 1) ((A (g y') * s) • g'.symm 1)
        have h1 (a : X.p.obj v.point) (z) : L.map α (a • z) = A a • L.map α z := L.map_smul α a z
        rw [square_eq_smul g, h1, ← hu, ← hsu, map_smul, map_smul, LinearMap.smul_apply, smul_smul,
          smul_smul, map_mul]
        congr 1
        ring }
  refine ⟨β, rfl, SquareRootPoint.Hom.ext hα (AddMonoidHom.ext fun y => ?_)⟩
  have h1 (a : X.p.obj v'.point) (z) : h'.root (a • z) = q' a • h'.root z := h'.root_smul a z
  have h2 (a : X.p.obj v.point) (z) : h.root (a • z) = q a • h.root z := h.root_smul a z
  change h'.root ((A (g y) * s) • g'.symm 1) = h.root y
  rw [h1, hg', map_mul, hs1, mul_one, hA, ← hg, ← h2, smul_symm_one]

/-- The value of a covector of the gerbe depends on the tangent vector of the prestack only. -/
private theorem toFun_eq_toFun {x : (squareRootGerbe L).obj} (hx : IsField (X.p.obj x.point))
    (ξ : Covector x) {v v' : (squareRootGerbe L).obj} {h : v ⟶ x} {h' : v' ⟶ x} {w : X.obj}
    (m : w ⟶ v.point) (m' : w ⟶ v'.point) (hm : m ≫ h.point = m' ≫ h'.point)
    {E : tangentVectors (X.p.map h.point).hom} {E' : tangentVectors (X.p.map h'.point).hom}
    (hE : ∀ a, E.1 ((X.p.map m).hom a) = E'.1 ((X.p.map m').hom a)) :
    ξ.toFun h E = ξ.toFun h' E' := by
  obtain ⟨v₁, n, h₁, e, hn, he, hh⟩ := exists_deformation h fun _ : PUnit => E
  obtain ⟨v₁', n', h₁', e', hn', he', hh'⟩ := exists_deformation h' fun _ : PUnit => E'
  obtain ⟨D, hD⟩ := exists_tangentVector_eq_snd hh .unit
  obtain ⟨D', hD'⟩ := exists_tangentVector_eq_snd hh' .unit
  obtain ⟨α, hα, hc⟩ := X.exists_factor (m ≫ n.point) (m' ≫ n'.point)
    (CommAlgCat.ofHom (e.trans e'.symm).toAlgHom) (by
      ext a
      refine e'.injective ?_
      change _ = e' (e'.symm (e ((X.p.map (m ≫ n.point)).hom a)))
      rw [e'.apply_symm_apply, map_comp_hom, map_comp_hom]
      refine (he' _).trans ((he _).trans ?_).symm
      have h1 : (X.p.map h.point).hom ((X.p.map m).hom a) =
          (X.p.map h'.point).hom ((X.p.map m').hom a) := by rw [← map_comp_hom, hm, map_comp_hom]
      exact congrArg₂ _ (congrArg _ h1) (congrArg _ (funext fun _ => hE a)))
  have hα' (a) : e' ((X.p.map α).hom a) = e a := by
    rw [hα]
    exact e'.apply_symm_apply _
  obtain ⟨β, rfl, hβ⟩ := exists_hom hx h₁ h₁' (α := α) (X.hom_ext_of_factor (m ≫ n.point) (by
      ext a
      refine (map_comp_hom α h₁'.point a).trans ((hh' _).trans ?_)
      rw [hα']
      exact (hh a).symm) (by
      have h1 : n.point ≫ h₁.point = h.point := congrArg SquareRootPoint.Hom.point hn
      have h2 : n'.point ≫ h₁'.point = h'.point := congrArg SquareRootPoint.Hom.point hn'
      rw [← Category.assoc, hc, Category.assoc, h2, ← hm, Category.assoc, h1]))
    (surjective_of_eq_fst hh) (fun a b => mul_eq_zero_of_eq_fst hh)
    (surjective_of_eq_fst hh') (fun a b => mul_eq_zero_of_eq_fst hh')
  refine (ξ.toFun_eq n hn (D' := D) fun a => ?_).trans
    ((ξ.toFun_eq β hβ (D' := D') fun a => ?_).trans
      (ξ.toFun_eq n' hn' (D' := D') fun a => ?_).symm)
  · rw [hD, he]
    simp
  · rw [hD, hD']
    exact congrFun (congrArg TrivSqZeroExt.snd (hα' a)) _
  · rw [hD', he']
    simp

/-- **The covectors of the gerbe of square roots are those of the prestack**: the gerbe is étale. -/
theorem exists_covector_point {x : (squareRootGerbe L).obj} (hx : IsField (X.p.obj x.point))
    (ξ : Covector x) :
    ∃ η : Covector (X := X) x.point, ∀ ⦃w : (squareRootGerbe L).obj⦄ (g : w ⟶ x)
      (D : tangentVectors (X.p.map g.point).hom), η.toFun g.point D = ξ.toFun g D := by
  choose v h m hm E hE using fun (w : X.obj) (g : w ⟶ x.point) => exists_lifts hx g
  refine ⟨{ toFun := fun w g =>
              { toFun := fun D => ξ.toFun (h w g) (E w g D)
                map_add' := fun D D' => ?_
                map_smul' := fun c D => ?_ }
            map_comp := fun w w' n g D => ?_ }, fun w g D => ?_⟩
  · refine (toFun_eq_toFun hx ξ (m w g) (m w g) rfl (E' := E w g D + E w g D') fun a => ?_).trans
      (map_add _ _ _)
    exact (hE w g _ a).trans (congrArg₂ _ (hE w g D a) (hE w g D' a)).symm
  · have h1 := toFun_eq_toFun hx ξ (h := h w g) (h' := h w g) (m w g) (m w g) rfl
      (E := E w g (c • D)) (E' := (c • E w g D : tangentVectors (X.p.map (h w g).point).hom))
      fun a => (hE w g _ a).trans (congrArg _ (hE w g D a)).symm
    exact h1.trans (map_smul (ξ.toFun (h w g)) _ _)
  · refine toFun_eq_toFun hx ξ (m w (n ≫ g)) (n ≫ m w' g) ?_ fun a => ?_
    · rw [hm, Category.assoc, hm]
    · exact (hE _ _ _ a).trans ((hE w' g D _).symm.trans
        (congrArg _ (map_comp_hom n (m w' g) a).symm))
  · refine toFun_eq_toFun hx ξ (m w.point g.point) (𝟙 w.point) ?_ fun a => ?_
    · rw [hm, Category.id_comp]
    · rw [hE, CategoryTheory.Functor.map_id]
      rfl

end LanglandsStatement
