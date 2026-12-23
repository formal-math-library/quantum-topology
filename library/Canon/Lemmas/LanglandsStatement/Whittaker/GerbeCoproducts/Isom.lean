import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Algebra
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.RingHom.Finite

/-!
# Isomorphisms of two square roots

Given two points of the gerbe of square roots and a morphism of the points below them, the pairs
of morphisms from the two into one point over that morphism are corepresented: the isomorphisms
of the square roots compatible with the pairings are the points of a finite algebra, whose
products of generators are read off from the pairings.

## Main results

* `LanglandsStatement.SquareRootPoint.exists_isom`: the corepresenting point.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace LanglandsStatement

open DerivedGeometry

section Module

variable {R : Type u} [CommRing R] {N P : Type u} [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- An invertible module has finitely many elements and forms that give coordinates. -/
theorem exists_coordinates [Module.Invertible R N] :
    ∃ (n : ℕ) (y : Fin n → N) (ξ : Fin n → Module.Dual R N), ∀ z, ∑ i, ξ i z • y i = z := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R N
  refine ⟨n, fun i => f (Pi.single i 1), fun i => (LinearMap.proj i).comp g, fun z => ?_⟩
  calc ∑ i, g z i • f (Pi.single i 1) = f (∑ i, g z i • Pi.single i (1 : R)) := by
        simp [map_sum]
    _ = f (g z) := congrArg f (by simp [← Pi.single_smul', Finset.univ_sum_single])
    _ = z := LinearMap.congr_fun hfg z

/-- A family of elements of an invertible module spans when its products under a pairing that
identifies the tensor square with an invertible module span. -/
theorem span_range_eq_top_of_products [Module.Invertible R N] [Module.Invertible R P] {ι : Type u}
    (b : N →ₗ[R] N →ₗ[R] P) (hb : Function.Surjective (TensorProduct.lift b)) (z : ι → N)
    (hz : Submodule.span R (Set.range fun p : ι × ι => b (z p.1) (z p.2)) = ⊤) :
    Submodule.span R (Set.range z) = ⊤ := by
  obtain ⟨n, y, ξ, hy⟩ := exists_coordinates (R := R) (N := N)
  refine Submodule.eq_top_iff'.2 fun w => hy w ▸ Submodule.sum_mem _ fun i _ => ?_
  let T : N ⊗[R] N →ₗ[R] N := (TensorProduct.rid R N).toLinearMap ∘ₗ (ξ i).lTensor N
  have hT : ∀ a b', T (a ⊗ₜ b') = ξ i b' • a := fun a b' => by simp [T]
  rw [← hT]
  have hspan : Submodule.span R (Set.range fun p : ι × ι => z p.1 ⊗ₜ[R] z p.2) = ⊤ := by
    refine Submodule.map_injective_of_injective
      (Module.Invertible.bijective_of_surjective hb).1 ?_
    rw [Submodule.map_top, LinearMap.range_eq_top.2 hb, Submodule.map_span, ← Set.range_comp]
    simpa only [Function.comp_def, TensorProduct.lift.tmul] using hz
  have hw : y i ⊗ₜ[R] w ∈ Submodule.span R (Set.range fun p : ι × ι => z p.1 ⊗ₜ[R] z p.2) :=
    hspan ▸ Submodule.mem_top
  have := Submodule.mem_map_of_mem (f := T) hw
  rw [Submodule.map_span] at this
  refine Submodule.span_le.2 ?_ this
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
  rw [hT]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.1, rfl⟩)

end Module

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **Isomorphisms of two square roots over a morphism of the points below them** are corepresented
by a point over a finite algebra. -/
theorem SquareRootPoint.exists_isom (Q Q' : SquareRootPoint L) (θ : Q.point ⟶ Q'.point) :
    ∃ (C : SquareRootPoint L) (m : Q ⟶ C) (n : Q' ⟶ C),
      m.point = θ ≫ n.point ∧ (X.p.map n.point).hom.toRingHom.Finite ∧
      ∀ {Y : SquareRootPoint L} (f : Q ⟶ Y) (g : Q' ⟶ Y), f.point = θ ≫ g.point →
        ∃! t : C ⟶ Y, m ≫ t = f ∧ n ≫ t = g := by
  let A := X.p.obj Q.point
  let A' := X.p.obj Q'.point
  let σ : A →+* A' := (X.p.map θ).hom.toRingHom
  let _ : Algebra A A' := σ.toAlgebra
  obtain ⟨d, y, ξ, hy⟩ := exists_coordinates (R := A') (N := Q'.root)
  have hξ : ∀ η : Module.Dual A' Q'.root, ∑ i, η (y i) • ξ i = η := fun η =>
    LinearMap.ext fun z => by
      conv_rhs => rw [← hy z]
      simp [map_sum, mul_comm]
  let e₂ := LinearEquiv.ofBijective (TensorProduct.lift Q'.square)
    (Module.Invertible.bijective_of_surjective Q'.square_surjective)
  let contract (η η' : Module.Dual A' Q'.root) : Q'.root ⊗[A'] Q'.root →ₗ[A'] A' :=
    TensorProduct.lift ((LinearMap.mul A' A').compl₁₂ η η')
  -- the algebra of isomorphisms of the roots
  let gen : Module.Dual A' Q'.root × Q.root → Module.Dual A' Q'.root ⊗[A] Q.root :=
    fun p => p.1 ⊗ₜ p.2
  have hgen : Submodule.span A' (Set.range gen) = ⊤ := Submodule.eq_top_iff'.2 fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul η x => exact Submodule.subset_span ⟨(η, x), rfl⟩
    | add a b ha hb => exact Submodule.add_mem _ ha hb
  obtain ⟨B, _, _, v, hfin, hv, huniv⟩ := exists_finite_universal_products gen hgen
    fun p p' => contract p.1 p'.1 (e₂.symm (L.map θ (Q.square p.2 p'.2)))
  let _ : Algebra k B := ((algebraMap A' B).comp (algebraMap k A')).toAlgebra
  have : IsScalarTower k A' B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨C, μ, e, hμ⟩ := Q'.exists_lift_iso
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A' B) : X.p.obj Q'.point ⟶ CommAlgCat.of k B)
  let ev : (Module.Dual A' Q'.root) → Q.root → X.p.obj C.point := fun η x => e.hom.hom (v (η ⊗ₜ x))
  have hμ' : ∀ a, (X.p.map μ.point).hom a = e.hom.hom (algebraMap A' B a) := fun a => by
    rw [hμ]; rfl
  have ev_add : ∀ η x x', ev η (x + x') = ev η x + ev η x' := fun η x x' => by
    simp [ev, tmul_add]
  have ev_smul : ∀ η (r : A) x,
      ev η (r • x) = (X.p.map (θ ≫ μ.point)).hom r * ev η x := fun η r x => by
    rw [Functor.map_comp]
    change _ = (X.p.map μ.point).hom (σ r) * _
    rw [hμ', ← map_mul, ← Algebra.smul_def, ← map_smul, smul_tmul']
    simp only [ev, ← smul_tmul]
    rfl
  let h : Q.root →+ C.root :=
    { toFun := fun x => ∑ i, ev (ξ i) x • μ.root (y i)
      map_zero' := by simp [ev]
      map_add' := fun x x' => by simp [ev_add, add_smul, Finset.sum_add_distrib] }
  have h_smul : ∀ (r : A) x, h (r • x) = (X.p.map (θ ≫ μ.point)).hom r • h x := fun r x => by
    simp [h, ev_smul, Finset.smul_sum, mul_smul]
  have hsq : ∀ x x', L.map (θ ≫ μ.point) (Q.square x x') = C.square (h x) (h x') := fun x x' => by
    have hw : ∀ w : Q'.root ⊗[A'] Q'.root,
        ∑ i, ∑ j, contract (ξ i) (ξ j) w • Q'.square (y i) (y j) =
          TensorProduct.lift Q'.square w := fun w => by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        conv_rhs => rw [TensorProduct.lift.tmul, ← hy a, ← hy b]
        simp only [contract, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
          LinearMap.mul_apply', map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
          Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [mul_comm]
      | add a b ha hb => simp only [map_add, add_smul, Finset.sum_add_distrib, ha, hb]
    have hq : ∀ i j, C.square (ev (ξ i) x • μ.root (y i)) (ev (ξ j) x' • μ.root (y j)) =
        L.map μ.point (contract (ξ i) (ξ j) (e₂.symm (L.map θ (Q.square x x'))) •
          Q'.square (y i) (y j)) := fun i j => by
      rw [LinearMap.map_smul₂, map_smul, smul_smul, ← μ.map_square, L.map_smul, hμ',
        ← hv (ξ i, x) (ξ j, x'), map_mul]
    change _ = C.square (∑ i, ev (ξ i) x • μ.root (y i)) (∑ j, ev (ξ j) x' • μ.root (y j))
    rw [map_sum C.square, LinearMap.sum_apply]
    simp_rw [map_sum, hq]
    simp_rw [← map_sum]
    rw [hw, L.map_comp]
    exact congrArg _ (e₂.apply_symm_apply _).symm
  have hspan : Submodule.span (X.p.obj C.point) (Set.range h) = ⊤ := by
    refine span_range_eq_top_of_products C.square C.square_surjective h
      (top_unique (L.span_range_map (θ ≫ μ.point) ▸ Submodule.span_le.2 ?_))
    rintro _ ⟨l, rfl⟩
    obtain ⟨w, rfl⟩ := Q.square_surjective l
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => exact Submodule.subset_span ⟨(a, b), by simp [hsq]⟩
    | add a b ha hb => simpa using add_mem ha hb
  refine ⟨C, ⟨θ ≫ μ.point, h, h_smul, hspan, hsq⟩, μ, rfl, ?_, fun {Y} f g hfg => ?_⟩
  · rw [hμ]
    exact (RingHom.Finite.of_surjective e.hom.hom.toRingHom
      (CommAlgCat.algEquivOfIso e).surjective).comp (RingHom.finite_algebraMap.2 hfin)
  -- the point of the algebra of a pair of morphisms
  let S := X.p.obj Y.point
  let σY : A' →+* S := (X.p.map g.point).hom.toRingHom
  let _ : Algebra A' S := σY.toAlgebra
  have : IsScalarTower k A' S := IsScalarTower.of_algebraMap_eq fun c =>
    ((X.p.map g.point).hom.commutes c).symm
  have hσ : ∀ r : A, (X.p.map f.point).hom r = σY (σ r) := fun r => by
    rw [hfg, Functor.map_comp]; rfl
  choose η₀ hη₀ _ using fun i : Fin d => existsUnique_semilinear_factor (P := S)
    (σ := σY) (τ := RingHom.id S) g.root g.root_smul g.span_range_root
    (σY.toAddMonoidHom.comp (ξ i).toAddMonoidHom) fun r z => by simp
  let η (α : Module.Dual A' Q'.root) : Y.root →ₗ[S] S :=
    { toFun := fun z => ∑ i, σY (α (y i)) * η₀ i z
      map_add' := fun z z' => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun s z => by simp [(hη₀ _).1, Finset.mul_sum, mul_left_comm] }
  have hη : ∀ α z, η α (g.root z) = σY (α z) := fun α z => by
    simp only [η, LinearMap.coe_mk, AddHom.coe_mk, (hη₀ _).2]
    conv_rhs => rw [← hy z]
    simp [map_sum, mul_comm]
  let w : (Module.Dual A' Q'.root) ⊗[A] Q.root →+ S := TensorProduct.liftAddHom
    { toFun := fun α =>
        { toFun := fun x => η α (f.root x)
          map_zero' := by simp
          map_add' := fun x x' => by simp }
      map_zero' := by ext; simp [η]
      map_add' := fun α α' => by ext; simp [η, add_mul, Finset.sum_add_distrib] }
    fun r α x => by
      change η (r • α) (f.root x) = η α (f.root (r • x))
      rw [f.root_smul, map_smul, hσ]
      simp [η, Finset.mul_sum, Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_assoc]
  let wl : (Module.Dual A' Q'.root) ⊗[A] Q.root →ₗ[A'] S :=
    { toFun := w
      map_add' := map_add w
      map_smul' := fun a z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul α x =>
          simp [w, η, Finset.mul_sum, Algebra.smul_def, RingHom.algebraMap_toAlgebra, smul_tmul',
            mul_assoc]
        | add u u' hu hu' => simp_all }
  have hwrel : ∀ p p' : Module.Dual A' Q'.root × Q.root, wl (gen p) * wl (gen p') =
      algebraMap A' S
      (contract p.1 p'.1 (e₂.symm (L.map θ (Q.square p.2 p'.2)))) := fun p p' => by
    let Φ : Y.root ⊗[S] Y.root →ₗ[S] S :=
      TensorProduct.lift ((LinearMap.mul S S).compl₁₂ (η p.1) (η p'.1))
    have hz : ∀ z : Q'.root ⊗[A'] Q'.root, ∃ z' : Y.root ⊗[S] Y.root,
        TensorProduct.lift Y.square z' = L.map g.point (TensorProduct.lift Q'.square z) ∧
          Φ z' = σY (contract p.1 p'.1 z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul a b =>
        exact ⟨g.root a ⊗ₜ g.root b, by
          rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul, g.map_square],
          by simp [Φ, contract, hη]⟩
      | add a b ha hb =>
        obtain ⟨a', ha', ha''⟩ := ha
        obtain ⟨b', hb', hb''⟩ := hb
        exact ⟨a' + b', by simp [ha', hb'], by simp [ha'', hb'']⟩
    obtain ⟨z', hz', hz''⟩ := hz (e₂.symm (L.map θ (Q.square p.2 p'.2)))
    refine Eq.trans ?_ hz''
    rw [show z' = f.root p.2 ⊗ₜ f.root p'.2 from
      (Module.Invertible.bijective_of_surjective Y.square_surjective).1 (by
        rw [hz', TensorProduct.lift.tmul, ← f.map_square, hfg, L.map_comp]
        exact congrArg _ (e₂.apply_symm_apply _))]
    simp [wl, w, gen, Φ]
  obtain ⟨φ, hφ, hφu⟩ := huniv S wl hwrel
  let γ : X.p.obj C.point ⟶ S := e.inv ≫ CommAlgCat.ofHom (φ.restrictScalars k)
  have hγev : ∀ α x, γ.hom (ev α x) = η α (f.root x) := fun α x => by
    change φ ((e.hom ≫ e.inv).hom _) = _
    rw [Iso.hom_inv_id]
    exact hφ _
  have hγ : (squareRootGerbe L).p.map g = (squareRootGerbe L).p.map μ ≫ γ := by
    change X.p.map g.point = X.p.map μ.point ≫ γ
    ext a
    change σY a = φ (e.inv.hom ((X.p.map μ.point).hom a))
    rw [hμ']
    change σY a = φ ((e.hom ≫ e.inv).hom (algebraMap A' B a))
    rw [Iso.hom_inv_id]
    exact (φ.commutes a).symm
  obtain ⟨t, ht, hμt⟩ := (squareRootGerbe L).exists_factor μ g γ hγ
  replace ht : X.p.map t.point = γ := ht
  have hid : ∀ z, ∑ i, η (ξ i) z • g.root (y i) = z := by
    intro z
    refine DFunLike.congr_fun (semilinear_ext (τ := RingHom.id S) g.span_range_root
      (g := { toFun := fun z => ∑ i, η (ξ i) z • g.root (y i), map_zero' := by simp,
              map_add' := fun z z' => by simp [add_smul, Finset.sum_add_distrib] })
      (h := AddMonoidHom.id Y.root)
      (fun s z => by simp [Finset.smul_sum, mul_smul]) (fun _ _ => rfl) ?_) z
    rintro _ ⟨z', rfl⟩
    change ∑ i, η (ξ i) (g.root z') • g.root (y i) = g.root z'
    conv_rhs => rw [← hy z', map_sum]
    simp only [hη, g.root_smul]
    rfl
  have hroot : ∀ (t' : C ⟶ Y), μ ≫ t' = g → ∀ x,
      t'.root (h x) = ∑ i, (X.p.map t'.point).hom (ev (ξ i) x) • g.root (y i) :=
    fun t' ht' x => by
      simp [h, map_sum, t'.root_smul, ← ht']
  refine ⟨t, ⟨SquareRootPoint.Hom.ext ?_ (AddMonoidHom.ext fun x => ?_), hμt⟩,
    fun t' ⟨ht₁, ht₂⟩ => ?_⟩
  · change (θ ≫ μ.point) ≫ t.point = f.point
    rw [hfg, Category.assoc, ← hμt]
    rfl
  · refine (hroot t hμt x).trans (Eq.trans ?_ (hid (f.root x)))
    rw [ht]
    exact Finset.sum_congr rfl fun i _ => congrArg (· • _) (hγev _ x)
  -- uniqueness: the algebra map is determined by the images of the generators
  have hbase : ∀ a, (X.p.map t'.point).hom ((X.p.map μ.point).hom a) = σY a := fun a =>
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
      ((X.p.map_comp μ.point t'.point).symm.trans
        (congrArg (fun m : Q' ⟶ Y => X.p.map m.point) ht₂))) a
  let φ' : B →ₐ[A'] S :=
    { ((e.hom ≫ X.p.map t'.point).hom : B →ₐ[k] S).toRingHom with
      commutes' := fun a => by
        change (X.p.map t'.point).hom (e.hom.hom (algebraMap A' B a)) = σY a
        rw [← hμ']
        exact hbase a }
  have hφ' : φ' = φ := hφu φ' fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul α x => ?_
    change (X.p.map t'.point).hom (ev α x) = η α (f.root x)
    rw [← ht₁, SquareRootPoint.comp_root, hroot t' ht₂, map_sum]
    simp only [map_smul, hη, smul_eq_mul]
    have hα : α ⊗ₜ[A] x = ∑ i, α (y i) • (ξ i ⊗ₜ[A] x) := by
      simp_rw [smul_tmul', ← sum_tmul, hξ]
    simp only [ev]
    rw [hα, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Algebra.smul_def, map_mul, ← hμ', map_mul, mul_comm, hbase]
  have ht' : (squareRootGerbe L).p.map t' = γ := by
    change X.p.map t'.point = γ
    rw [← cancel_epi e.hom]
    simp only [γ, Iso.hom_inv_id_assoc]
    exact CommAlgCat.hom_ext (AlgHom.ext fun b => DFunLike.congr_fun hφ' b)
  exact (squareRootGerbe L).hom_ext_of_factor μ (ht'.trans ht.symm) (ht₂.trans hμt.symm)

end LanglandsStatement

end
