import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.DoubleCover
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Coproducts of points of the gerbe with generators

Let a line have a generator at a point of a prestack.  The coproduct of two copies of the point of
the gerbe with this generator is a double cover of the coproduct below the gerbe, given by a square
root of the quotient of the two images of the generator.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_doubleCover`: double covers.
* `LanglandsStatement.SquareRootPoint.exists_coproduct_ofGenerator`: the coproduct.
* `LanglandsStatement.SquareRootPoint.exists_coproduct_sup_ker_ne_top`: all components of a closed
  subset meet the diagonal or its product with minus one.
-/

noncomputable section

universe u

open CategoryTheory
open scoped QuadraticAlgebra

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k)

/-- **Double covers**: over each point there is a universal one with a square root of a function. -/
theorem exists_doubleCover (c : X.obj) (v : X.p.obj c) :
    ∃ (d : X.obj) (π : c ⟶ d) (u : X.p.obj d), u ^ 2 = (X.p.map π).hom v ∧
      (Function.Bijective fun p : X.p.obj c × X.p.obj c ↦
        (X.p.map π).hom p.1 + (X.p.map π).hom p.2 * u) ∧
      ∀ {y : X.obj} (h : c ⟶ y) (a : X.p.obj y), a ^ 2 = (X.p.map h).hom v →
        ∃! g : d ⟶ y, π ≫ g = h ∧ (X.p.map g).hom u = a := by
  let B := QuadraticAlgebra (X.p.obj c) v 0
  have : IsScalarTower k (X.p.obj c) B := .of_algebraMap_eq fun _ => rfl
  obtain ⟨d, π, e, hπ⟩ := X.exists_lift_iso c (CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ B))
  have hπ' (x) : (X.p.map π).hom x = e.hom.hom (algebraMap (X.p.obj c) B x) := by
    rw [hπ]
    rfl
  have hb : Function.Bijective fun p : X.p.obj c × X.p.obj c ↦
      (X.p.map π).hom p.1 + (X.p.map π).hom p.2 * e.hom.hom (ω : B) := by
    convert (CommAlgCat.algEquivOfIso e).bijective.comp
      (QuadraticAlgebra.equivProd v 0).symm.bijective using 1
    funext p
    change _ = e.hom.hom (⟨p.1, p.2⟩ : B)
    rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def, map_add, map_mul, hπ', hπ']
  refine ⟨d, π, e.hom.hom (ω : B), ?_, hb, fun {y} h a ha => ?_⟩
  · rw [hπ', ← map_pow, sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul,
      add_zero]
  · let := (X.p.map h).hom.toRingHom.toAlgebra
    have : IsScalarTower k (X.p.obj c) (X.p.obj y) :=
      .of_algebraMap_eq fun r => ((X.p.map h).hom.commutes r).symm
    let l : B →ₐ[X.p.obj c] X.p.obj y := QuadraticAlgebra.lift ⟨a, by
      rw [← sq, ha, zero_smul, add_zero, Algebra.smul_def, mul_one]
      rfl⟩
    obtain ⟨g, hg, hgh⟩ := X.exists_factor π h (e.inv ≫ CommAlgCat.ofHom (l.restrictScalars k)) (by
      rw [hπ, Category.assoc, e.hom_inv_id_assoc]
      ext x
      exact (l.commutes x).symm)
    have hgu : (X.p.map g).hom (e.hom.hom (ω : B)) = a := by
      rw [hg]
      exact (congrArg l (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom e.hom_inv_id) _)).trans
        (congrArg Subtype.val (QuadraticAlgebra.lift.symm_apply_apply _))
    refine ⟨g, ⟨hgh, hgu⟩, fun g' hg' => X.hom_ext_of_factor π ?_ (hg'.1.trans hgh.symm)⟩
    have hh (x) : (X.p.map g').hom ((X.p.map π).hom x) = (X.p.map g).hom ((X.p.map π).hom x) := by
      refine AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (?_ : X.p.map π ≫ X.p.map g' =
        X.p.map π ≫ X.p.map g)) x
      rw [← Functor.map_comp, ← Functor.map_comp, hg'.1, hgh]
    ext x
    obtain ⟨p, rfl⟩ := hb.surjective x
    simp only [map_add, map_mul, hg'.2, hgu, hh]

end DerivedGeometry.ClassicalPrestack

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- A map out of a point of the gerbe with a generator gives a generator of the root at its target,
whose square is the image of the generator of the line. -/
theorem SquareRootPoint.exists_square_eq_of_hom {a : X.obj} {e : L.module a}
    {he : Submodule.span (X.p.obj a) {e} = ⊤} {Q : SquareRootPoint L} (μ : ofGenerator a e he ⟶ Q) :
    ∃ (χ : a ⟶ Q.point) (δ : Q.root), μ.point = χ ∧ μ.root (1 : X.p.obj a) = δ ∧
      Submodule.span (X.p.obj Q.point) {δ} = ⊤ ∧ Q.square δ δ = L.map χ e := by
  refine ⟨μ.point, _, rfl, rfl, top_unique (μ.span_range_root ▸ Submodule.span_le.2 ?_), ?_⟩
  · rintro _ ⟨r, rfl⟩
    refine Submodule.mem_span_singleton.2 ⟨(X.p.map μ.point).hom r, ?_⟩
    exact (μ.root_smul r (1 : X.p.obj a)).symm.trans (congrArg μ.root (mul_one (M := X.p.obj a) r))
  · exact (μ.map_square (1 : X.p.obj a) (1 : X.p.obj a)).symm.trans (congrArg (L.map μ.point)
      (show ((1 : X.p.obj a) * 1) • e = e by rw [one_mul, one_smul]))

/-- **The coproduct of two copies of a point of the gerbe with a generator** is the double cover
given by the quotient of the two generators. -/
theorem SquareRootPoint.exists_coproduct_ofGenerator {w c₀ : X.obj} {l : L.module w}
    (hl : Submodule.span (X.p.obj w) {l} = ⊤) {m₀ n₀ : w ⟶ c₀}
    (hc₀ : ∀ {y : X.obj} (f g : w ⟶ y), ∃! h : c₀ ⟶ y, m₀ ≫ h = f ∧ n₀ ≫ h = g) :
    ∃ (c : SquareRootPoint L) (m n : ofGenerator w l hl ⟶ c) (π : c₀ ⟶ c.point) (v : X.p.obj c₀)
      (u : X.p.obj c.point),
      (∀ {y : SquareRootPoint L} (f g : ofGenerator w l hl ⟶ y),
        ∃! h : c ⟶ y, m ≫ h = f ∧ n ≫ h = g) ∧
      m₀ ≫ π = m.point ∧ n₀ ≫ π = n.point ∧ L.map m₀ l = v • L.map n₀ l ∧
      u ^ 2 = (X.p.map π).hom v ∧ m.root (1 : X.p.obj w) = u • n.root (1 : X.p.obj w) ∧
      Function.Bijective fun p : X.p.obj c₀ × X.p.obj c₀ ↦
        (X.p.map π).hom p.1 + (X.p.map π).hom p.2 * u := by
  have hspan {b : X.obj} (φ : w ⟶ b) : Submodule.span (X.p.obj b) {L.map φ l} = ⊤ := by
    refine top_unique (L.span_range_map φ ▸ Submodule.span_le.2 ?_)
    rintro _ ⟨x, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (hl ▸ Submodule.mem_top (x := x))
    exact Submodule.mem_span_singleton.2 ⟨_, (L.map_smul φ r l).symm⟩
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.1
    (hspan n₀ ▸ Submodule.mem_top (x := L.map m₀ l))
  obtain ⟨v', hv'⟩ := Submodule.mem_span_singleton.1
    (hspan m₀ ▸ Submodule.mem_top (x := L.map n₀ l))
  have hvu : v' * v = 1 := smul_left_injective_of_span_eq_top (hspan n₀) (by
    rw [mul_smul, hv, hv', one_smul])
  obtain ⟨d, π, u, hu, hb, hd⟩ := X.exists_doubleCover c₀ v
  let c : SquareRootPoint L := ofGenerator d (L.map (n₀ ≫ π) l) (hspan _)
  obtain ⟨n, hn, hn1⟩ := exists_hom_ofGenerator (he := hl) c (n₀ ≫ π) (1 : X.p.obj d)
    Ideal.span_singleton_one ((congrArg (· • L.map (n₀ ≫ π) l) (mul_one (1 : X.p.obj d))).trans
      (one_smul _ _))
  have huu : IsUnit u := by
    refine isUnit_of_mul_isUnit_left (y := u) ?_
    rw [← sq, hu]
    exact (isUnit_iff_exists_inv'.2 ⟨v', hvu⟩).map _
  have hm0 : (u * u) • L.map (n₀ ≫ π) l = L.map (m₀ ≫ π) l := by
    rw [← sq, hu, L.map_comp, L.map_comp, ← L.map_smul, hv]
  obtain ⟨m, hm, hm1⟩ := exists_hom_ofGenerator (he := hl) c (m₀ ≫ π) u
    (Ideal.span_singleton_eq_top.2 huu) hm0
  refine ⟨c, m, n, π, v, u, fun {y} f g => ?_, hm.symm, hn.symm, hv.symm, hu, ?_, hb⟩
  · obtain ⟨χ, δ, hχ, hδ, -, hδs⟩ := exists_square_eq_of_hom f
    obtain ⟨χ', δ', hχ', hδ', hδt', hδs'⟩ := exists_square_eq_of_hom g
    obtain ⟨h₀, ⟨rfl, rfl⟩, hu₀⟩ := hc₀ χ χ'
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hδt' ▸ Submodule.mem_top (x := δ))
    have ha : a ^ 2 = (X.p.map h₀).hom v := by
      refine smul_left_injective_of_span_eq_top (hspan (n₀ ≫ h₀)) ?_
      rw [L.map_comp, ← L.map_smul, hv, ← L.map_comp, ← L.map_comp, ← hδs, ← hδs', map_smul,
        LinearMap.map_smul₂, smul_smul, sq]
    obtain ⟨h, ⟨rfl, rfl⟩, huniq⟩ := hd h₀ a ha
    obtain ⟨t, rfl, ht⟩ := exists_hom_ofGenerator (he := hspan (n₀ ≫ π)) y h δ' hδt' (by
      rw [hδs', ← L.map_comp, Category.assoc])
    have hroot (t : c ⟶ y) : t.root u = (X.p.map t.point).hom u • t.root (1 : X.p.obj d) :=
      (congrArg t.root (mul_one u).symm).trans (t.root_smul u _)
    have hpoint (t : c ⟶ y) : (m ≫ t).point = m₀ ≫ π ≫ t.point ∧ (n ≫ t).point = n₀ ≫ π ≫ t.point :=
      ⟨(congrArg (fun z : w ⟶ d => z ≫ t.point) hm).trans (Category.assoc m₀ π t.point),
        (congrArg (fun z : w ⟶ d => z ≫ t.point) hn).trans (Category.assoc n₀ π t.point)⟩
    refine ⟨t, ⟨hom_ofGenerator_ext ((hpoint t).1.trans hχ.symm) ((congrArg t.root hm1).trans
      ((hroot t).trans ((congrArg _ ht).trans hδ.symm))), hom_ofGenerator_ext
        ((hpoint t).2.trans hχ'.symm) ((congrArg t.root hn1).trans (ht.trans hδ'.symm))⟩,
          fun t' ⟨h1, h2⟩ => ?_⟩
    have h3 : t'.root (1 : X.p.obj d) = δ' := (congrArg t'.root hn1).symm.trans
      ((congrArg (fun g : ofGenerator w l hl ⟶ y => g.root (1 : X.p.obj w)) h2).trans hδ')
    have h4 : (X.p.map t'.point).hom u • δ' = (X.p.map t.point).hom u • δ' :=
      (congrArg _ h3).symm.trans ((hroot t').symm.trans ((congrArg t'.root hm1).symm.trans
        ((congrArg (fun f : ofGenerator w l hl ⟶ y => f.root (1 : X.p.obj w)) h1).trans hδ)))
    exact hom_ofGenerator_ext (huniq _ ⟨hu₀ _
      ⟨(hpoint t').1.symm.trans ((congrArg Hom.point h1).trans hχ),
        (hpoint t').2.symm.trans ((congrArg Hom.point h2).trans hχ')⟩,
      smul_left_injective_of_span_eq_top hδt' h4⟩) (h3.trans ht.symm)
  · rw [hm1, hn1]
    exact (mul_one u).symm

/-- **The diagonal and its product with minus one** meet all components of the inverse image of a
closed subset, if the diagonal does so below the gerbe. -/
theorem SquareRootPoint.exists_coproduct_sup_ker_ne_top {w c₀ : X.obj} {l : L.module w}
    (hl : Submodule.span (X.p.obj w) {l} = ⊤) {m₀ n₀ : w ⟶ c₀}
    (hc₀ : ∀ {y : X.obj} (f g : w ⟶ y), ∃! h : c₀ ⟶ y, m₀ ≫ h = f ∧ n₀ ≫ h = g) {e₀ : c₀ ⟶ w}
    (hm₀ : m₀ ≫ e₀ = 𝟙 w) (hn₀ : n₀ ≫ e₀ = 𝟙 w) {I : Ideal (X.p.obj w)}
    (hI : ∀ q ∈ (I.map (X.p.map m₀).hom).minimalPrimes, q ⊔ RingHom.ker (X.p.map e₀).hom ≠ ⊤) :
    ∃ (c : SquareRootPoint L) (m n : ofGenerator w l hl ⟶ c),
      (∀ {y : SquareRootPoint L} (f g : ofGenerator w l hl ⟶ y),
        ∃! h : c ⟶ y, m ≫ h = f ∧ n ≫ h = g) ∧
      ∀ q ∈ (I.map (X.p.map m.point).hom).minimalPrimes, ∃ e : c ⟶ ofGenerator w l hl,
        m ≫ e = 𝟙 _ ∧ (n ≫ e = 𝟙 _ ∨ n ≫ e = (gerbeNeg L).hom.app (ofGenerator w l hl)) ∧
          q ⊔ RingHom.ker (X.p.map e.point).hom ≠ ⊤ := by
  obtain ⟨c, m, n, π, v, u, hc, hm, hn, -, hu, hr, hb⟩ := exists_coproduct_ofGenerator hl hc₀
  refine ⟨c, m, n, hc, fun q hq => ?_⟩
  obtain ⟨e₁, ⟨hm₁, hn₁⟩, -⟩ := hc (𝟙 _) (𝟙 _)
  obtain ⟨e₂, ⟨hm₂, hn₂⟩, -⟩ := hc (𝟙 _) ((gerbeNeg L).hom.app (ofGenerator w l hl))
  -- the two sections lie over the diagonal
  let ε (e : c ⟶ ofGenerator w l hl) : c.point ⟶ w := e.point
  have hπ (e : c ⟶ ofGenerator w l hl) (h1 : (m ≫ e).point = 𝟙 w) (h2 : (n ≫ e).point = 𝟙 w) :
      π ≫ ε e = e₀ :=
    (hc₀ (𝟙 w) (𝟙 w)).unique ⟨(Category.assoc m₀ π (ε e)).symm.trans
      ((congrArg (fun z => z ≫ ε e) hm).trans h1), (Category.assoc n₀ π (ε e)).symm.trans
        ((congrArg (fun z => z ≫ ε e) hn).trans h2)⟩ ⟨hm₀, hn₀⟩
  have h1 := hπ e₁ (congrArg Hom.point hm₁) (congrArg Hom.point hn₁)
  have h2 := hπ e₂ (congrArg Hom.point hm₂) (congrArg Hom.point hn₂)
  let ρ (e : ofGenerator w l hl ⟶ ofGenerator w l hl) : X.p.obj w := e.root (1 : X.p.obj w)
  have hρ (e : c ⟶ ofGenerator w l hl) : ρ (m ≫ e) = (X.p.map (ε e)).hom u * ρ (n ≫ e) :=
    (congrArg e.root hr).trans (e.root_smul u _)
  have hu₁ : (X.p.map (ε e₁)).hom u = 1 := by
    have h3 := hρ e₁
    rw [hm₁, hn₁] at h3
    exact (mul_one _).symm.trans h3.symm
  have hu₂ : (X.p.map (ε e₂)).hom u = -1 := by
    have h3 := hρ e₂
    rw [hm₂, hn₂] at h3
    have h4 : (1 : X.p.obj w) = (X.p.map (ε e₂)).hom u * -1 := h3
    rw [h4, mul_neg_one, neg_neg]
  let := (X.p.map π).hom.toRingHom.toAlgebra
  have hcomp (e : c ⟶ ofGenerator w l hl) (h : π ≫ ε e = e₀) :
      (X.p.map (ε e)).hom.toRingHom.comp (algebraMap (X.p.obj c₀) (X.p.obj c.point)) =
        (X.p.map e₀).hom.toRingHom := by
    rw [← h, X.p.map_comp]
    rfl
  have hIm : (I.map (X.p.map m₀).hom).map (algebraMap (X.p.obj c₀) (X.p.obj c.point)) =
      I.map (X.p.map (m₀ ≫ π)).hom := by
    rw [X.p.map_comp]
    exact Ideal.map_map (X.p.map m₀).hom.toRingHom _
  have key := sup_ker_ne_top_or_of_sq (A := X.p.obj c₀) (B := X.p.obj c.point) hu hb
    (e₁ := (X.p.map (ε e₁)).hom.toRingHom) (e₂ := (X.p.map (ε e₂)).hom.toRingHom) hu₁ hu₂
    ((hcomp e₁ h1).trans (hcomp e₂ h2).symm) (I := I.map (X.p.map m₀).hom)
    (by rw [hcomp e₁ h1]; exact hI) (q := q) (by rw [hIm, hm]; exact hq)
  exact key.elim (fun h => ⟨e₁, hm₁, .inl hn₁, h⟩) fun h => ⟨e₂, hm₂, .inr hn₂, h⟩

end LanglandsStatement
