/-
Vanishing of higher Tor and projective dimension along a product of rings.
-/
import Canon.Lemmas.FloerLinks.Webster.CornerFreeness
import Canon.Lemmas.FloerLinks.Webster.Moves.ExtOrthogonal
import Canon.Lemmas.FloerLinks.Webster.Moves.Inflation

/-!
# Higher Tor along a product of rings

Let a ring map between finite products of rings be a product of ring maps. If each of these has
no higher `Tor` of the target with itself and finite projective dimension, then so has the whole.

## Main results

* `FloerLinks.Webster.isTorAcyclic_and_dimension_of_bijective`: isomorphisms and zero.
* `FloerLinks.Webster.isTorAcyclic_of_piece`: modules over a projective quotient of the ring.
* `FloerLinks.Webster.isTorAcyclic_of_piecewise`,
  `FloerLinks.Webster.exists_hasProjectiveDimensionLT_of_pieces`: products.
-/

noncomputable section

universe u

open MulOpposite BalancedTensorProduct CategoryTheory

namespace FloerLinks.Webster

section Piece

variable {A C : Type u} [Ring A] [Ring C] {p : A →+* C} (hp : Function.Surjective p)

include hp

/-- Tensors over a ring are tensors over a quotient of it where both factors live over this. -/
theorem tensor_quotient_injective {M N : Type u} [AddCommGroup M] [Module Cᵐᵒᵖ M]
    [Module Aᵐᵒᵖ M] (hM : ∀ (a : A) (m : M), op a • m = op (p a) • m) [AddCommGroup N]
    [Module C N] [Module A N] (hN : ∀ (a : A) (y : N), a • y = p a • y) :
    Function.Injective (lift (tmulHom C M N) fun m a y => by
      rw [hM, hN, tmulHom_balanced] : BalancedTensorProduct A M N →+ _) := by
  let back : BalancedTensorProduct C M N →+ BalancedTensorProduct A M N :=
    lift (tmulHom A M N) fun m x y => by
      obtain ⟨a, rfl⟩ := hp x
      rw [← hM, ← hN, tmulHom_balanced]
  refine Function.LeftInverse.injective (g := back) fun z => ?_
  induction z using tmul_induction with
  | zero => rw [map_zero, map_zero]
  | tmul m y => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- If a map of modules over a quotient stays injective after tensoring over the quotient with
`N₀`, it does after tensoring over the ring with a module that `N₀` splits off where the ring
acts on the map. -/
theorem injective_map_of_piece {c : A} (hc : p c = 1) {K F N N₀ : Type u} [AddCommGroup K]
    [Module Cᵐᵒᵖ K] [Module Aᵐᵒᵖ K] (hK : ∀ (a : A) (m : K), op a • m = op (p a) • m)
    [AddCommGroup F] [Module Cᵐᵒᵖ F] [Module Aᵐᵒᵖ F]
    (hF : ∀ (a : A) (m : F), op a • m = op (p a) • m) [AddCommGroup N] [Module A N]
    [AddCommGroup N₀] [Module C N₀] [Module A N₀] (hN₀ : ∀ (a : A) (y : N₀), a • y = p a • y)
    (g : N →ₗ[A] N₀) (t : N₀ →ₗ[A] N) (htg : ∀ x, t (g x) = c • x) (f : K →ₗ[Aᵐᵒᵖ] F)
    (f₀ : K →ₗ[Cᵐᵒᵖ] F) (hff : ∀ m, f m = f₀ m)
    (h : Function.Injective (map f₀ (LinearMap.id : N₀ →ₗ[C] N₀))) :
    Function.Injective (map f (LinearMap.id : N →ₗ[A] N)) := by
  let u : BalancedTensorProduct A K N₀ →+ BalancedTensorProduct C K N₀ :=
    lift (tmulHom C K N₀) fun m a y => by rw [hK, hN₀, tmulHom_balanced]
  let v : BalancedTensorProduct A F N₀ →+ BalancedTensorProduct C F N₀ :=
    lift (tmulHom C F N₀) fun m a y => by rw [hF, hN₀, tmulHom_balanced]
  have huv : ∀ z, v (map f LinearMap.id z) = map f₀ LinearMap.id (u z) := fun z => by
    induction z using tmul_induction with
    | zero => simp only [map_zero]
    | tmul m y =>
      show tmulHom C F N₀ (f m) y = tmulHom C F N₀ (f₀ m) y
      rw [hff]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hgt : ∀ z : BalancedTensorProduct A K N,
      map (LinearMap.id : K →ₗ[Aᵐᵒᵖ] K) t (map LinearMap.id g z) = z := fun z => by
    induction z using tmul_induction with
    | zero => simp only [map_zero]
    | tmul m y =>
      simp only [map_tmulHom, LinearMap.id_apply, htg]
      rw [← tmulHom_balanced, hK, hc, op_one, one_smul]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have h1 : map f (LinearMap.id : N₀ →ₗ[A] N₀) (map LinearMap.id g z) = 0 := by
    have h2 := congrArg (map (LinearMap.id : F →ₗ[Aᵐᵒᵖ] F) g) hz
    rw [map_zero] at h2
    rw [← h2, map_map, map_map]
    simp only [LinearMap.comp_id, LinearMap.id_comp]
  have h2 : u (map LinearMap.id g z) = 0 := h (by rw [← huv, h1, map_zero, map_zero])
  rw [← hgt z, tensor_quotient_injective hp hK hN₀ (h2.trans (map_zero u).symm), map_zero]

/-- The same for the first `Tor` along a projective presentation over the quotient. -/
theorem torOneVanishes_of_piece {c : A} (hc : p c = 1) {K F M N N₀ : Type u} [AddCommGroup K]
    [Module Cᵐᵒᵖ K] [Module Aᵐᵒᵖ K] (hK : ∀ (a : A) (m : K), op a • m = op (p a) • m)
    [AddCommGroup F] [Module Cᵐᵒᵖ F] [Module Aᵐᵒᵖ F] [Module.Projective Cᵐᵒᵖ F]
    [Module.Projective Aᵐᵒᵖ F] (hF : ∀ (a : A) (m : F), op a • m = op (p a) • m)
    [AddCommGroup M] [Module Cᵐᵒᵖ M] [Module Aᵐᵒᵖ M]
    (hM : ∀ (a : A) (m : M), op a • m = op (p a) • m) [AddCommGroup N] [Module A N]
    [AddCommGroup N₀] [Module C N₀] [Module A N₀] (hN₀ : ∀ (a : A) (y : N₀), a • y = p a • y)
    (g : N →ₗ[A] N₀) (t : N₀ →ₗ[A] N) (htg : ∀ x, t (g x) = c • x) (f : K →ₗ[Cᵐᵒᵖ] F)
    (q : F →ₗ[Cᵐᵒᵖ] M) (hf : Function.Injective f) (hfq : Function.Exact f q)
    (hq : Function.Surjective q) (h : TorOneVanishes C M N₀) : TorOneVanishes A M N := by
  refine (torOneVanishes_iff_left (f := inflateMap hK hF f) (g := inflateMap hF hM q) hf hfq
    hq).2 ?_
  exact injective_map_of_piece hp hc hK hF hN₀ g t htg _ f (fun _ => rfl)
    ((torOneVanishes_iff_left hf hfq hq).1 h)

omit hp in
/-- The shift along a projective presentation over the quotient. -/
theorem torVanishes_succ_of_piece {K F M N : Type u} [AddCommGroup K]
    [Module Cᵐᵒᵖ K] [Module Aᵐᵒᵖ K] (hK : ∀ (a : A) (m : K), op a • m = op (p a) • m)
    [AddCommGroup F] [Module Cᵐᵒᵖ F] [Module Aᵐᵒᵖ F] [Module.Projective Aᵐᵒᵖ F]
    (hF : ∀ (a : A) (m : F), op a • m = op (p a) • m)
    [AddCommGroup M] [Module Cᵐᵒᵖ M] [Module Aᵐᵒᵖ M]
    (hM : ∀ (a : A) (m : M), op a • m = op (p a) • m) [AddCommGroup N] [Module A N]
    (f : K →ₗ[Cᵐᵒᵖ] F) (q : F →ₗ[Cᵐᵒᵖ] M) (hf : Function.Injective f) (hfq : Function.Exact f q)
    (hq : Function.Surjective q) {n : ℕ} (h : TorVanishes A K n N) :
    TorVanishes A M (n + 1) N :=
  (torVanishes_succ_iff_left (f := inflateMap hK hF f) (g := inflateMap hF hM q) hf hfq hq n).2 h

variable [Module Aᵐᵒᵖ C] (hr : ∀ (a : A) (x : C), op a • x = x * p a)
  [Module.Projective Aᵐᵒᵖ C] {c : A} (hc : p c = 1)

include hr hc

/-- Let `C` be a projective quotient of `A` in which `c` is `1`, and let `N₀` be a `C`-module
through which `c` acts on `N`. Then a module over `C` without higher `Tor` with `N₀` over `C` has
none with `N` over `A`. -/
theorem isTorAcyclic_of_piece {N N₀ : Type u} [AddCommGroup N] [Module A N] [AddCommGroup N₀]
    [Module C N₀] [Module A N₀] (hN₀ : ∀ (a : A) (y : N₀), a • y = p a • y) (g : N →ₗ[A] N₀)
    (t : N₀ →ₗ[A] N) (htg : ∀ x, t (g x) = c • x) {M : Type u} [AddCommGroup M] [Module Cᵐᵒᵖ M]
    [Module Aᵐᵒᵖ M] (hM : ∀ (a : A) (m : M), op a • m = op (p a) • m)
    (h : IsTorAcyclic C M N₀) : IsTorAcyclic A M N := by
  intro n
  induction n generalizing M with
  | zero =>
    let := inflateModule p (LinearMap.ker (rightCover C M))
    have : Module.Projective Aᵐᵒᵖ (M →₀ C) := projective_finsupp M C
    have : Module.Projective Cᵐᵒᵖ C := projective_self_op C
    have : Module.Projective Cᵐᵒᵖ (M →₀ C) := projective_finsupp M C
    exact torOneVanishes_of_piece (K := LinearMap.ker (rightCover C M)) (F := M →₀ C) hp hc
      (fun _ _ => rfl)
      (fun a x => Finsupp.ext fun m => hr a (x m)) hM hN₀ g t htg
      (LinearMap.ker (rightCover C M)).subtype (rightCover C M) Subtype.val_injective
      (LinearMap.exact_subtype_ker_map _) (rightCover_surjective C M) (h 0)
  | succ n ih =>
    let := inflateModule p (LinearMap.ker (rightCover C M))
    have : Module.Projective Aᵐᵒᵖ (M →₀ C) := projective_finsupp M C
    have : Module.Projective Cᵐᵒᵖ C := projective_self_op C
    have : Module.Projective Cᵐᵒᵖ (M →₀ C) := projective_finsupp M C
    refine torVanishes_succ_of_piece (p := p) (K := LinearMap.ker (rightCover C M)) (F := M →₀ C)
      (fun _ _ => rfl)
      (fun a x => Finsupp.ext fun m => hr a (x m)) hM
      (LinearMap.ker (rightCover C M)).subtype (rightCover C M) Subtype.val_injective
      (LinearMap.exact_subtype_ker_map _) (rightCover_surjective C M)
      (ih (M := LinearMap.ker (rightCover C M)) (fun _ _ => rfl) fun m => ?_)
    exact (torVanishes_succ_iff_left Subtype.val_injective
      (LinearMap.exact_subtype_ker_map (rightCover C M)) (rightCover_surjective C M) m).1
      (h (m + 1))

end Piece

section Pieces

variable {A B : Type u} [Ring A] [Ring B] (π : A →+* B) {ι : Type*} [Fintype ι] {C D : ι → Type u}
  [∀ i, Ring (C i)] [∀ i, Ring (D i)] (p : ∀ i, A →+* C i) (r : ∀ i, B →+* D i)
  (φ : ∀ i, C i →+* D i) (hA : Function.Bijective fun a i => p i a)
  (hB : Function.Bijective fun b i => r i b) (hπ : ∀ a i, r i (π a) = φ i (p i a))

omit [Fintype ι] in
include hA in
/-- A quotient of a product onto one of the rings is onto, and has a projective section. -/
theorem piece_surjective_projective (i : ι) : Function.Surjective (p i) ∧
    letI := Module.compHom (C i) (p i).op
    Module.Projective Aᵐᵒᵖ (C i) := by
  classical
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hA.2 (Pi.single i x)
    exact ⟨a, (congrFun ha i).trans (Pi.single_eq_same i x)⟩
  · let : Module Aᵐᵒᵖ (C i) := Module.compHom (C i) (p i).op
    let back : C i → A := fun x => (Equiv.ofBijective _ hA).symm (Pi.single i x)
    have hback : ∀ x j, p j (back x) = Pi.single i x j := fun x => congrFun
      (Equiv.ofBijective_apply_symm_apply _ hA (Pi.single i x))
    let s : C i →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ :=
      { toFun := fun x => op (back x)
        map_add' := fun x y => congrArg op (hA.1 (funext fun j => by
          simp only [map_add, hback, Pi.single_add, Pi.add_apply, unop_op]))
        map_smul' := fun a x => congrArg op (hA.1 (funext fun j => by
          show p j (back (x * p i a.unop)) = p j (back x * a.unop)
          rw [map_mul, hback, hback]
          rcases eq_or_ne j i with rfl | h
          · simp
          · simp [Pi.single_eq_of_ne h])) }
    let r' : Aᵐᵒᵖ →ₗ[Aᵐᵒᵖ] C i :=
      { toFun := fun a => p i a.unop
        map_add' := fun a b => map_add (p i) _ _
        map_smul' := fun a b => map_mul (p i) b.unop a.unop }
    exact Module.Projective.of_split s r' (LinearMap.ext fun x => by
      show p i (back x) = x
      rw [hback, Pi.single_eq_same])

include hA hB hπ

/-- **A product of maps without higher `Tor` has none.** -/
theorem isTorAcyclic_of_piecewise
    (h : ∀ i, letI := Module.compHom (D i) (φ i)
      letI := Module.compHom (D i) (φ i).op
      IsTorAcyclic (C i) (D i) (D i)) :
    letI := Module.compHom B π
    letI := Module.compHom B π.op
    IsTorAcyclic A B B := by
  classical
  let : Module A B := Module.compHom B π
  let : Module Aᵐᵒᵖ B := Module.compHom B π.op
  let : ∀ i, Module A (D i) := fun i => Module.compHom (D i) ((φ i).comp (p i))
  let : ∀ i, Module Aᵐᵒᵖ (D i) := fun i => Module.compHom (D i) ((φ i).comp (p i)).op
  let back : ∀ i, D i → B := fun i x => (Equiv.ofBijective _ hB).symm (Pi.single i x)
  have hback : ∀ i x j, r j (back i x) = Pi.single i x j := fun i x => congrFun
    (Equiv.ofBijective_apply_symm_apply _ hB (Pi.single i x))
  have hadd : ∀ i x y, back i (x + y) = back i x + back i y := fun i x y => hB.1 (funext fun j => by
    simp only [map_add, hback, Pi.single_add, Pi.add_apply])
  let gl : ∀ i, B →ₗ[A] D i := fun i =>
    { toFun := r i
      map_add' := map_add (r i)
      map_smul' := fun a x => by
        show r i (π a * x) = φ i (p i a) * r i x
        rw [map_mul, hπ] }
  let tl : ∀ i, D i →ₗ[A] B := fun i =>
    { toFun := back i
      map_add' := hadd i
      map_smul' := fun a x => hB.1 (funext fun j => by
        show r j (back i (φ i (p i a) * x)) = r j (π a * back i x)
        rw [map_mul, hπ, hback, hback]
        rcases eq_or_ne j i with rfl | h
        · simp
        · simp [Pi.single_eq_of_ne h]) }
  let gr : ∀ i, B →ₗ[Aᵐᵒᵖ] D i := fun i =>
    { toFun := r i
      map_add' := map_add (r i)
      map_smul' := fun a x => by
        show r i (x * π a.unop) = r i x * φ i (p i a.unop)
        rw [map_mul, hπ] }
  let tr : ∀ i, D i →ₗ[Aᵐᵒᵖ] B := fun i =>
    { toFun := back i
      map_add' := hadd i
      map_smul' := fun a x => hB.1 (funext fun j => by
        show r j (back i (x * φ i (p i a.unop))) = r j (back i x * π a.unop)
        rw [map_mul, hπ, hback, hback]
        rcases eq_or_ne j i with rfl | h
        · simp
        · simp [Pi.single_eq_of_ne h]) }
  intro n
  refine TorVanishes.of_family_left (M' := D) gr tr (fun x => ⟨Finset.univ, fun T hT => ?_⟩)
    fun i => ?_
  · refine hB.1 (funext fun j => ?_)
    show r j (∑ m ∈ T, back m (r m x)) = r j x
    rw [map_sum, Finset.sum_congr rfl fun m _ => hback m (r m x) j,
      Finset.sum_pi_single, if_pos (hT (Finset.mem_univ j))]
  let : Module (C i) (D i) := Module.compHom (D i) (φ i)
  let : Module (C i)ᵐᵒᵖ (D i) := Module.compHom (D i) (φ i).op
  let : Module Aᵐᵒᵖ (C i) := Module.compHom (C i) (p i).op
  have := (piece_surjective_projective p hA i).2
  obtain ⟨c, hc⟩ := hA.2 (Pi.single i 1)
  refine isTorAcyclic_of_piece (N₀ := D i) (piece_surjective_projective p hA i).1
    (fun _ _ => rfl) ((congrFun hc i).trans (Pi.single_eq_same i (1 : C i))) (fun _ _ => rfl)
    (gl i) (tl i) (fun x => hB.1 (funext fun j => ?_)) (fun _ _ => rfl) (h i) n
  show r j (back i (r i x)) = r j (π c * x)
  rw [hback, map_mul, hπ, show p j c = _ from congrFun hc j]
  rcases eq_or_ne j i with rfl | hji
  · simp
  · simp [Pi.single_eq_of_ne hji]

/-- **A product of maps of finite projective dimension has finite projective dimension.** -/
theorem exists_hasProjectiveDimensionLT_of_pieces
    (h : ∀ i, letI := Module.compHom (D i) (φ i).op
      ∃ d, HasProjectiveDimensionLT (ModuleCat.of (C i)ᵐᵒᵖ (D i)) d) :
    letI := Module.compHom B π.op
    ∃ d, HasProjectiveDimensionLT (ModuleCat.of Aᵐᵒᵖ B) d := by
  classical
  let : Module Aᵐᵒᵖ B := Module.compHom B π.op
  let : ∀ i, Module Aᵐᵒᵖ (D i) := fun i => Module.compHom (D i) ((φ i).comp (p i)).op
  let back : ∀ i, D i → B := fun i x => (Equiv.ofBijective _ hB).symm (Pi.single i x)
  have hback : ∀ i x j, r j (back i x) = Pi.single i x j := fun i x => congrFun
    (Equiv.ofBijective_apply_symm_apply _ hB (Pi.single i x))
  let gr : ∀ i, B →ₗ[Aᵐᵒᵖ] D i := fun i =>
    { toFun := r i
      map_add' := map_add (r i)
      map_smul' := fun a x => by
        show r i (x * π a.unop) = r i x * φ i (p i a.unop)
        rw [map_mul, hπ] }
  let tr : ∀ i, D i →ₗ[Aᵐᵒᵖ] B := fun i =>
    { toFun := back i
      map_add' := fun x y => hB.1 (funext fun j => by
        simp only [map_add, hback, Pi.single_add, Pi.add_apply])
      map_smul' := fun a x => hB.1 (funext fun j => by
        show r j (back i (x * φ i (p i a.unop))) = r j (back i x * π a.unop)
        rw [map_mul, hπ, hback, hback]
        rcases eq_or_ne j i with rfl | h
        · simp
        · simp [Pi.single_eq_of_ne h]) }
  choose d hd using h
  let e := Finset.univ.sup d
  refine ⟨e + 1, hasProjectiveDimensionLT_of_sum
    (Z := fun i => ModuleCat.of Aᵐᵒᵖ (D i)) (fun i => ?_)
    (fun i => ModuleCat.ofHom (gr i)) (fun i => ModuleCat.ofHom (tr i))
    (ModuleCat.hom_ext (LinearMap.ext fun x => hB.1 (funext fun j => ?_)))⟩
  · let : Module (C i)ᵐᵒᵖ (D i) := Module.compHom (D i) (φ i).op
    let : Module Aᵐᵒᵖ (C i) := Module.compHom (C i) (p i).op
    let : Module A (C i) := Module.compHom (C i) (p i)
    have := (piece_surjective_projective p hA i).2
    have := hd i
    exact hasProjectiveDimensionLT_inflation (π := p i) (A' := C i) (fun _ _ => rfl) (d := 0)
      (hasProjectiveDimensionLT_succ_of_projective (C i) 0) e (fun _ _ => rfl)
      (hasProjectiveDimensionLT_of_ge _ (d i) _
        (le_trans (Finset.le_sup (f := d) (Finset.mem_univ i)) (Nat.le_succ e)))
  · rw [ModuleCat.hom_sum]
    show r j ((∑ m, (ModuleCat.ofHom (gr m) ≫ ModuleCat.ofHom (tr m)).hom) x) = r j x
    rw [LinearMap.sum_apply, map_sum]
    exact (Finset.sum_congr rfl fun m _ => hback m (r m x) j).trans
      (by rw [Finset.sum_pi_single, if_pos (Finset.mem_univ j)])

end Pieces

/-- Where the target is zero or the map is bijective there is no higher `Tor` and the projective
dimension is finite. -/
theorem isTorAcyclic_and_dimension_of_bijective {A B : Type u} [Ring A] [Ring B] (π : A →+* B)
    (h : Subsingleton B ∨ Function.Bijective π) :
    (letI := Module.compHom B π
    letI := Module.compHom B π.op
    IsTorAcyclic A B B) ∧
    letI := Module.compHom B π.op
    ∃ d, HasProjectiveDimensionLT (ModuleCat.of Aᵐᵒᵖ B) d := by
  let : Module A B := Module.compHom B π
  let : Module Aᵐᵒᵖ B := Module.compHom B π.op
  have : Module.Projective Aᵐᵒᵖ B := by
    rcases h with h | h
    · infer_instance
    · exact Module.Projective.of_equiv' (LinearEquiv.ofBijective
        ({ toFun := fun a => π a.unop
           map_add' := fun a b => map_add π _ _
           map_smul' := fun a b => map_mul π b.unop a.unop } : Aᵐᵒᵖ →ₗ[Aᵐᵒᵖ] B)
        ⟨fun a b e => unop_injective (h.1 e), fun x => (h.2 x).elim fun a ha => ⟨op a, ha⟩⟩)
  exact ⟨isTorAcyclic_of_projective_left, 1, hasProjectiveDimensionLT_succ_of_projective B 0⟩

end FloerLinks.Webster

end
