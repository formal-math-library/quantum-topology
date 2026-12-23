/-
Resolutions of functors on a preorder by small parts.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.Deformation

/-!
# Small parts

Let `F` be a functor on a preorder with values in complexes.  An element `s` below `e` is a squeezed
form of `e` if `F` has the same values at both.  Let `V₁` be a squeezed form of `V`, and let the
small elements below `V` lie in elements `e` with squeezed forms `s ≤ V₁`, such that finitely many
of these pairs `(e, s)` over a small element always have a lower bound.  Then contractions of the
resolution of `F` by small elements at `V₁`, and at the elements of these pairs, give one at `V`.

## Main results

* `FurtherProofs.BlobAction.contractsBelow_succ`: the resolution by small elements is contractible
  in one more degree.
-/

noncomputable section

universe u v w

namespace FurtherProofs.BlobAction

open Finsupp OrderChains

variable {k : Type u} [CommRing k] {P : Type v} [Preorder P] {F : Coefficients.{u, v, w} k P}
  {S S' : Set P} {V V₁ : P}

namespace Coefficients

variable (F)

/-- The map from the value at an element of `e` to the value at a squeezed form of `e`. -/
def squeeze (n : ℕ) {q e s : P} (hq : q ≤ e) (hs : s ≤ e) (h : Function.Bijective (F.res n hs)) :
    F.X n q →ₗ[k] F.X n s :=
  (LinearEquiv.ofBijective (F.res n hs) h).symm.toLinearMap ∘ₗ F.res n hq

variable {F}

theorem res_squeeze {n : ℕ} {q e s : P} (hq : q ≤ e) (hs : s ≤ e)
    (h : Function.Bijective (F.res n hs)) (x : F.X n q) :
    F.res n hs (F.squeeze n hq hs h x) = F.res n hq x :=
  (LinearEquiv.ofBijective (F.res n hs) h).apply_symm_apply _

theorem squeeze_res {n : ℕ} {q e s q' e' s' : P} (hq : q ≤ e) (hs : s ≤ e)
    (h : Function.Bijective (F.res n hs)) (hq' : q' ≤ e') (hs' : s' ≤ e')
    (h' : Function.Bijective (F.res n hs')) (hqq : q ≤ q') (hee : e ≤ e') (hss : s ≤ s')
    (x : F.X n q) :
    F.res n hss (F.squeeze n hq hs h x) = F.squeeze n hq' hs' h' (F.res n hqq x) := by
  refine h'.1 ?_
  rw [res_squeeze, F.res_res, F.res_res, ← F.res_res n hs hee, res_squeeze, F.res_res]

theorem d_squeeze {n : ℕ} {q e s : P} (hq : q ≤ e) (hs : s ≤ e)
    (h : ∀ n, Function.Bijective (F.res n hs)) (x : F.X (n + 1) q) :
    F.d n s (F.squeeze (n + 1) hq hs (h _) x) = F.squeeze n hq hs (h n) (F.d n q x) := by
  refine (h n).1 ?_
  rw [res_squeeze, ← F.d_res, res_squeeze, F.d_res]

end Coefficients

/-- Let the resolution by `S'` be contractible below `m` on `S`, and let its inclusion into the
resolution by `S` be homotopic at `V` to a map that factors through the resolution at `V₁`.  If the
latter is contractible below `m + 1`, then so is the resolution by `S` at `V`. -/
theorem contractsBelow_succ_of_factor (hS : S' ⊆ S) {m : ℕ}
    (hS' : ∀ q ≤ V, q ∈ S → ContractsBelow (F.resolution S') q m) (hV : V₁ ≤ V)
    (h₁ : ContractsBelow (F.resolution S) V₁ (m + 1))
    {i : ∀ n, F.chains S' n V →ₗ[k] F.chains S n V}
    (hi : ∀ n, i n = act F OrderHom.id OrderHom.id S' S LinearMap.id n V n [] V)
    (f : ∀ n, F.chains S' n V →ₗ[k] F.chains S n V₁)
    (hf : ∀ n < m, ∀ y, F.dChains S n V₁ (f (n + 1) y) = f n (F.dChains S' n V y))
    (N : ∀ n, F.chains S' n V →ₗ[k] F.chains S (n + 1) V)
    (hN0 : ∀ y, F.dChains S 0 V (N 0 y) = i 0 y - F.resChains S 0 hV (f 0 y))
    (hN1 : ∀ n < m, ∀ y, F.dChains S (n + 1) V (N (n + 1) y) + N n (F.dChains S' n V y) =
      i (n + 1) y - F.resChains S (n + 1) hV (f (n + 1) y)) :
    ContractsBelow (F.resolution S) V (m + 1) := by
  obtain rfl : i = fun n => act F OrderHom.id OrderHom.id S' S LinearMap.id n V n [] V := funext hi
  obtain ⟨r, hr, h, h0, h1⟩ := exists_homotopy_comp (L := F) (π := OrderHom.id) (V := V) (m := m)
    hS hS' (fun n => F.resChains S n hV ∘ₗ f n) N hN0 fun n hn => hN1 n (by exact_mod_cast hn)
  obtain ⟨c, c0, c1⟩ := h₁
  let r (n : ℕ) : F.chains S n V →ₗ[k] F.chains S' n V := r n
  let h (n : ℕ) : F.chains S n V →ₗ[k] F.chains S (n + 1) V := h n
  let c (n : ℕ) : F.chains S n V₁ →ₗ[k] F.chains S (n + 1) V₁ := c n
  have h0 (x : F.chains S 0 V) : F.dChains S 0 V (h 0 x) =
    x - F.resChains S 0 hV (f 0 (r 0 x)) := h0 x
  have h1 (n : ℕ) (hn : n < m) (x : F.chains S (n + 1) V) :
    F.dChains S (n + 1) V (h (n + 1) x) + h n (F.dChains S n V x) =
      x - F.resChains S (n + 1) hV (f (n + 1) (r (n + 1) x)) := h1 n (by exact_mod_cast hn) x
  have hr (n : ℕ) (hn : n < m) (x : F.chains S (n + 1) V) :
    F.dChains S' n V (r (n + 1) x) = r n (F.dChains S n V x) := hr n (by exact_mod_cast hn) x
  have c0 (y : F.chains S 0 V₁) : F.dChains S 0 V₁ (c 0 y) = y := c0 (by simp) y
  have c1 (n : ℕ) (hn : n < m) (y : F.chains S (n + 1) V₁) :
    F.dChains S (n + 1) V₁ (c (n + 1) y) + c n (F.dChains S n V₁ y) = y :=
      c1 n (by exact_mod_cast Nat.succ_lt_succ hn) y
  have h0' (x : F.chains S 0 V) :
      F.dChains S 0 V (h 0 x + F.resChains S 1 hV (c 0 (f 0 (r 0 x)))) = x := by
    rw [map_add, F.dChains_res, c0, h0, sub_add_cancel]
  have h1' (n : ℕ) (hn : n < m) (x : F.chains S (n + 1) V) : F.dChains S (n + 1) V
      (h (n + 1) x + F.resChains S (n + 2) hV (c (n + 1) (f (n + 1) (r (n + 1) x)))) +
        (h n (F.dChains S n V x) +
          F.resChains S (n + 1) hV (c n (f n (r n (F.dChains S n V x))))) = x := by
    rw [map_add, add_add_add_comm, F.dChains_res, ← map_add, ← hr n hn, ← hf n hn, c1 n hn, h1 n hn,
      sub_add_cancel]
  exact ⟨fun n => h n + F.resChains S (n + 1) hV ∘ₗ c n ∘ₗ f n ∘ₗ r n, fun _ => h0', fun n hn =>
    h1' n (by exact_mod_cast lt_of_succ_lt_add_one hn)⟩

/-- The pairs of `A` over the elements of `S'`. -/
def pairsOver (S' : Set P) (A : Set (P × P)) : Set (P × P × P) :=
  {a | a.1 ∈ S' ∧ a.1 ≤ a.2.1 ∧ a.2 ∈ A}

/-- If finitely many pairs of `E j` over an element of `S'` have a lower bound in `E (j + 1)`, then
the chains of `S'` are homologous to chains of pairs over them. -/
theorem exists_chains_pairsOver (hS : S' ⊆ S) {A : Set (P × P)} (hAV : ∀ a ∈ A, a ≤ (V, V₁))
    {E : ℕ → Set (P × P)} (hE : Monotone E) (hEA : ∀ j, E j ⊆ A) {N : ℕ}
    (hlb : ∀ q ∈ S', q ≤ V → ∀ j < N, ∀ s : Set (P × P), s.Finite → (∀ a ∈ s, q ≤ a.1 ∧ a ∈ E j) →
      ∃ b ∈ E (j + 1), q ≤ b.1 ∧ ∀ a ∈ s, b ≤ a) :
    ∃ (Θ : (List P →₀ ℤ) →ₗ[ℤ] List (P × P × P) →₀ ℤ) (θ : (List P →₀ ℤ) →ₗ[ℤ] List P →₀ ℤ),
      Θ (single [] 1) = single [] 1 ∧ θ (single [] 1) = 0 ∧
        ∀ j ≤ N, ∀ w, ∀ l ∈ listsOver (OrderHom.id : P →o P) S' w V j,
          (Θ (single l 1) ∈ supported ℤ ℤ
              (listsOver (OrderHom.fst : P × P × P →o P) (pairsOver S' A) w (V, V, V₁) j) ∧
            boundary (Θ (single l 1)) = Θ (boundary (single l 1))) ∧
          θ (single l 1) ∈ supported ℤ ℤ (listsOver (OrderHom.id : P →o P) S w V (j + 1)) ∧
            boundary (θ (single l 1)) + θ (boundary (single l 1)) =
              single l 1 - map (OrderHom.fst : P × P × P →o P) (Θ (single l 1)) := by
  classical
  have hpairs {B B' : Set (P × P)} (h : B ⊆ B') : pairsOver S' B ⊆ pairsOver S' B' :=
    fun a ha => ⟨ha.1, ha.2.1, h ha.2.2⟩
  obtain ⟨Θ, hΘ0, hΘ⟩ := exists_extension (π₁ := (OrderHom.id : P →o P))
    (π₂ := (OrderHom.fst : P × P × P →o P)) (S₁ := S') (S₂ := fun j => pairsOver S' (E j))
    (V₁ := V) (V₂ := (V, V, V₁)) (e := 0) (u := 1) (γ := 0) (N := N) (y₀ := single [] 1)
    (fun q hq hqV j hj z hz hdz => by
      refine exists_filling_of_lowerBound (hpairs (hE j.le_succ)) (fun s hs => ?_) hz hdz
      obtain ⟨b, hb, hqb, hbs⟩ := hlb q hq hqV j hj (s.image Prod.snd) (Finset.finite_toSet _)
        fun a ha => by
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
          exact ⟨(hs c hc).2.2.trans (hs c hc).1.2.1, (hs c hc).1.2.2⟩
      exact ⟨(q, b), ⟨⟨hq, hqb, hb⟩, ⟨hqV, hAV b (hEA _ hb)⟩, le_rfl⟩, fun a ha =>
        ⟨(hs a ha).2.2, hbs a.2 (Finset.mem_image_of_mem _ ha)⟩⟩)
    (fun j _ w l _ => ⟨zero_mem _, by simp⟩)
    (fun w => single_mem_supported ℤ 1 (nil_mem_listsOver _ _ w _))
    (by rw [boundary_single, faces, LinearMap.zero_apply])
  have hΘ : ∀ j ≤ N, ∀ w, ∀ l ∈ listsOver (OrderHom.id : P →o P) S' w V j,
      Θ (single l 1) ∈ supported ℤ ℤ
        (listsOver (OrderHom.fst : P × P × P →o P) (pairsOver S' A) w (V, V, V₁) j) ∧
      boundary (Θ (single l 1)) = Θ (boundary (single l 1)) := fun j hj w l hl =>
    ⟨supported_mono (listsOver_mono (hpairs (hEA j)) le_rfl _ j) (hΘ j hj w l hl).1,
      (hΘ j hj w l hl).2.trans (by rw [one_smul, LinearMap.zero_apply, add_zero])⟩
  obtain ⟨θ, hθ0, hθ⟩ := exists_extension (π₁ := (OrderHom.id : P →o P))
    (π₂ := (OrderHom.id : P →o P)) (S₁ := S') (S₂ := fun _ => S) (V₁ := V) (V₂ := V) (e := 1)
    (u := -1) (γ := LinearMap.id - map (OrderHom.fst : P × P × P →o P) ∘ₗ Θ) (N := N) (y₀ := 0)
    (fun q hq hqV j _ z hz hdz => exists_filling_of_lowerBound subset_rfl
      (fun s hs => ⟨q, ⟨hS hq, hqV, le_rfl⟩, fun a ha => (hs a ha).2.2⟩) hz hdz)
    (fun j hj w l hl => by
      obtain ⟨h1, h2⟩ := hΘ (j + 1) hj w l hl
      refine ⟨sub_mem (single_mem_supported ℤ 1 (listsOver_mono hS le_rfl V _ hl)) (apply_mem
        (fun l' => map_mem_listsOver (π₂ := OrderHom.id) (f := OrderHom.fst) (fun a => le_rfl)
          (fun a ha => hS ha.1) le_rfl) h1), ?_⟩
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply]
      rw [map_sub, boundary_map, h2]
      simp)
    (fun w => zero_mem _) (by simp [hΘ0])
  refine ⟨Θ, θ, hΘ0, hθ0, fun j hj w l hl => ⟨hΘ j hj w l hl, (hθ j hj w l hl).1, ?_⟩⟩
  rw [(hθ j hj w l hl).2, neg_one_smul, neg_add_cancel_comm]
  rfl

/-- **One more degree.**  Let `S'` be a part of `S` such that the resolution by `S'` is contractible
below `m` on `S`, and let `B` be a set of elements with squeezed forms, at which the resolution by
`S` is contractible below `m + 1`.  If the small elements below `V` lie in such elements below `V`,
and these are directed downwards, then the resolution by `S` is contractible below `m + 1` at `V`,
as soon as `V` has a squeezed form, too. -/
theorem contractsBelow_succ (hS : S' ⊆ S) {m : ℕ}
    (hS' : ∀ q ≤ V, q ∈ S → ContractsBelow (F.resolution S') q m) {B : Set (P × P)}
    (hB : ∀ a ∈ B, ContractsBelow (F.resolution S) a.2 (m + 1) ∧
      ∃ h : a.2 ≤ a.1, ∀ n, Function.Bijective (F.res n h))
    (hV : (V, V₁) ∈ B) {E : ℕ → Set (P × P)} (hE : Monotone E)
    (hEB : ∀ j, ∀ a ∈ E j, a ∈ B ∧ a ≤ (V, V₁) ∧ ContractsBelow (F.resolution S) a.1 (m + 1))
    (hlb : ∀ q ∈ S', q ≤ V → ∀ j ≤ m, ∀ s : Set (P × P), s.Finite → (∀ a ∈ s, q ≤ a.1 ∧ a ∈ E j) →
      ∃ b ∈ E (j + 1), q ≤ b.1 ∧ ∀ a ∈ s, b ≤ a) :
    ContractsBelow (F.resolution S) V (m + 1) := by
  let T : Set (P × P × P) := pairsOver S'
    {a | a ∈ B ∧ a ≤ (V, V₁) ∧ ContractsBelow (F.resolution S) a.1 (m + 1)}
  obtain ⟨Θ, θ, hΘ0, hθ0, h⟩ := exists_chains_pairsOver (N := m + 1) hS (fun a ha => ha.2.1) hE hEB
    fun q hq hqV j hj => hlb q hq hqV j (Nat.lt_succ_iff.1 hj)
  let π : P × P × P →o P := OrderHom.fst
  let V₂ : P × P × P := (V, V, V₁)
  have hT : ∀ a ∈ insert V₂ T, a.1 ≤ a.2.1 ∧ a.2 ∈ B := by
    rintro a (rfl | ha)
    exacts [⟨le_rfl, hV⟩, ⟨ha.2.1, ha.2.2.1⟩]
  have hU : ∀ ⦃p q : P × P × P⦄, p ∈ insert V₂ T → q ∈ T → q ≤ p → q ∈ insert V₂ T :=
    fun _ _ _ hq _ => Or.inr hq
  let e : ↥(insert V₂ T) →o P := ⟨fun a => a.1.2.1, fun _ _ h => h.2.1⟩
  let s : ↥(insert V₂ T) →o P := ⟨fun a => a.1.2.2, fun _ _ h => h.2.2⟩
  choose hc hs hbij using hB
  have hqe (a : ↥(insert V₂ T)) : a.1.1 ≤ e a := (hT a a.2).1
  have hse (a : ↥(insert V₂ T)) : s a ≤ e a := hs _ (hT a a.2).2
  have hbij (a : ↥(insert V₂ T)) (n : ℕ) : Function.Bijective (F.res n (hse a)) :=
    hbij _ (hT a a.2).2 n
  -- the values are moved to the squeezed forms
  obtain ⟨σ, hσ⟩ := exists_naturalMap (F := F.comp π) (f := s) (G := F.resolution S) (m := m) hU
    (fun n a => F.coeff S n _ ∘ₗ F.squeeze n (hqe a) (hse a) (hbij a n))
    (fun n a b h x => (F.resChains_coeff n _ _).trans (congrArg _ (Coefficients.squeeze_res
      (hqe a) _ _ (hqe b) _ _ (π.monotone h) (e.monotone h) (s.monotone h) x)))
    (fun n a x => (F.dChains_coeff n _).trans (congrArg _ (Coefficients.d_squeeze (hqe a) _
      (hbij a) x))) fun a ha => (hc _ ha.2.2.1).mono le_self_add
  -- this is homotopic to the projection
  have hTS : ∀ a ∈ T, π a ∈ S := fun a ha => hS ha.1
  let p (n : ℕ) (a : P × P × P) : (F.comp π).chains T n a →ₗ[k] F.chains S n (π a) :=
    mapChains F π OrderHom.id T S a (π a) π n
  have hp (n a) (x : F.X n (π a)) : p n a ((F.comp π).coeff T n a x) = F.coeff S n (π a) x :=
    (mapChains_coeff (L := F) (π₁ := π) (π₂ := OrderHom.id) (f := π) (fun _ => le_rfl) hTS
      (V₁ := a) le_rfl n x).trans (congrArg _ (F.res_self n _ x))
  let ε : NaturalMap (F.comp π) T e (F.resolution S) m :=
    { toFun := fun n a => F.resChains S n (hqe a) ∘ₗ p n a
      res_apply := fun n a b h y => (F.resChains_res n _ _ _).trans
        ((F.resChains_res n (π.monotone h) (hqe b) _).symm.trans (congrArg (F.resChains S n (hqe b))
          (resChains_mapChains (L := F) (π₁ := π) (π₂ := OrderHom.id) (f := π) (fun _ => le_rfl) hTS
            le_rfl le_rfl h (π.monotone h) n y)))
      d_apply := fun n _ a y => (F.dChains_res n _ _).trans (congrArg _ (dChains_mapChains (L := F)
        (π₁ := π) (π₂ := OrderHom.id) (f := π) (fun _ => le_rfl) hTS le_rfl n y)) }
  obtain ⟨K, -, K0, K1⟩ := exists_homotopy hU ε (σ.push hse)
    (fun n a x => ((congrArg _ (hp n a x)).trans (F.resChains_coeff n _ _)).trans (.trans
      (congrArg _ (Coefficients.res_squeeze (hqe a) (hse a) (hbij a n) x).symm)
        ((congrArg _ (hσ n a x)).trans (F.resChains_coeff n _ _)).symm))
    fun a ha => ha.2.2.2.2
  -- the maps at `V`
  let v₂ : ↥(insert V₂ T) := ⟨V₂, Or.inl rfl⟩
  have hVV : V₁ ≤ V := hse v₂
  let i (n : ℕ) : F.chains S' n V →ₗ[k] F.chains S n V :=
    act F OrderHom.id OrderHom.id S' S LinearMap.id n V n [] V
  let τ (n : ℕ) : F.chains S' n V →ₗ[k] (F.comp π).chains T n V₂ :=
    act F OrderHom.id π S' T Θ n V₂ n [] V
  let t (n : ℕ) : F.chains S' n V →ₗ[k] F.chains S (n + 1) V :=
    act F OrderHom.id OrderHom.id S' S θ (n + 1) V n [] V
  let σ' (n : ℕ) : (F.comp π).chains T n V₂ →ₗ[k] F.chains S n V₁ := σ.toFun n v₂
  let K' (n : ℕ) : (F.comp π).chains T n V₂ →ₗ[k] F.chains S (n + 1) V := K n v₂
  let p' (n : ℕ) : (F.comp π).chains T n V₂ →ₗ[k] F.chains S n V := p n V₂
  have hπ : ∀ {j w l}, l ∈ listsOver π T w V₂ j →
      map π (single l (1 : ℤ)) ∈ supported ℤ ℤ (listsOver (OrderHom.id : P →o P) S w V j) :=
    map_mem_listsOver (π₂ := OrderHom.id) (f := π) (fun a => le_rfl) hTS (V₁ := V₂) le_rfl
  have hi : ∀ j ≤ m + 1, ∀ w ≤ V, ∀ l ∈ listsOver (OrderHom.id : P →o P) S' w V j,
      LinearMap.id (R := ℤ) (single l (1 : ℤ)) ∈
        supported ℤ ℤ (listsOver (OrderHom.id : P →o P) S w V j) :=
    fun j _ w _ l hl => single_mem_supported ℤ 1 (listsOver_mono hS le_rfl V j hl)
  have hπΘ : ∀ j ≤ m + 1, ∀ w ≤ V, ∀ l ∈ listsOver (OrderHom.id : P →o P) S' w V j,
      (map π ∘ₗ Θ) (single l 1) ∈ supported ℤ ℤ (listsOver (OrderHom.id : P →o P) S w V j) :=
    fun j hj w _ l hl => apply_mem (fun _ => hπ) (h j hj w l hl).1.1
  have hτ (n : ℕ) (hn : n ≤ m) (y : F.chains S' (n + 1) V) :
      (F.comp π).dChains T n V₂ (τ (n + 1) y) = τ n (F.dChains S' n V y) :=
    dChains_act_of_mem (L := F) (π₁ := OrderHom.id) (V₁ := V) (V₂ := V₂) le_rfl
      (fun j hj w _ l hl => (h j hj w l hl).1) (Nat.succ_le_succ hn) y
  have hpτ (n : ℕ) (hn : n ≤ m + 1) (y : F.chains S' n V) : p' n (τ n y) =
      act F OrderHom.id OrderHom.id S' S (map π ∘ₗ Θ) n V n [] V y :=
    act_act (L := F) (π₁ := OrderHom.id) (π₂ := π) (π₃ := OrderHom.id) (V₁ := V) (V := V₂)
      (V₃ := V) le_rfl le_rfl (fun j hj w _ l hl => (h j hj w l hl).1.1) (fun _ _ _ _ _ => hπ) hn y
  have ht0 (y : F.chains S' 0 V) : F.dChains S 0 V (t 0 y) = i 0 y - p' 0 (τ 0 y) := by
    rw [hpτ 0 (Nat.zero_le _)]
    refine dChains_act_zero (L := F) (π₁ := OrderHom.id) (π₂ := OrderHom.id) (V₁ := V) (V := V)
      (θ := θ) (f := LinearMap.id) (g := map π ∘ₗ Θ) le_rfl (fun w _ => hθ0 ▸ zero_mem _)
      (fun w hw => hi 0 (Nat.zero_le _) w hw [] (nil_mem_listsOver _ _ _ _))
      (fun w hw => hπΘ 0 (Nat.zero_le _) w hw [] (nil_mem_listsOver _ _ _ _)) ?_ y
    rw [hθ0, map_zero, LinearMap.comp_apply, hΘ0, map_single]
    exact (sub_self _).symm
  have ht1 (n : ℕ) (hn : n < m) (y : F.chains S' (n + 1) V) : F.dChains S (n + 1) V (t (n + 1) y) +
      t n (F.dChains S' n V y) = i (n + 1) y - p' (n + 1) (τ (n + 1) y) := by
    rw [hpτ (n + 1) (Nat.succ_le_succ hn.le)]
    exact dChains_act_add_act (L := F) (π₁ := OrderHom.id) (π₂ := OrderHom.id) (V₁ := V) (V := V)
      (θ := θ) (f := LinearMap.id) (g := map π ∘ₗ Θ) (N := m + 1) le_rfl
      (fun j hj w _ l hl => (h j hj w l hl).2.1) hi hπΘ (fun j hj w _ l hl => (h j hj w l hl).2.2)
      (Nat.succ_le_succ hn.le) y
  have hK0 (y : (F.comp π).chains T 0 V₂) : F.dChains S 0 V (K' 0 y) =
      p' 0 y - F.resChains S 0 hVV (σ' 0 y) :=
    (K0 v₂ y).trans (congrArg (· - _) (F.resChains_self 0 _ _))
  have hK1 (n : ℕ) (hn : n < m) (y : (F.comp π).chains T (n + 1) V₂) :
      F.dChains S (n + 1) V (K' (n + 1) y) + K' n ((F.comp π).dChains T n V₂ y) =
        p' (n + 1) y - F.resChains S (n + 1) hVV (σ' (n + 1) y) :=
    (K1 n (by exact_mod_cast hn) v₂ y).trans (congrArg (· - _) (F.resChains_self (n + 1) _ _))
  refine contractsBelow_succ_of_factor hS hS' hVV (hc _ hV) (i := i) (fun _ => rfl)
    (fun n => σ' n ∘ₗ τ n) (fun n hn y => ?_) (fun n => t n + K' n ∘ₗ τ n) (fun y => ?_)
    fun n hn y => ?_
  · exact (σ.d_apply n (by exact_mod_cast hn) v₂ _).trans (congrArg (σ' n) (hτ n hn.le _))
  · rw [LinearMap.add_apply, map_add, ht0]
    exact (congrArg (_ + ·) (hK0 (τ 0 y))).trans (sub_add_sub_cancel _ _ _)
  · rw [LinearMap.add_apply, LinearMap.add_apply, map_add, add_add_add_comm, ht1 n hn,
      LinearMap.comp_apply, LinearMap.comp_apply, ← hτ n hn.le, hK1 n hn]
    exact sub_add_sub_cancel _ _ _

end FurtherProofs.BlobAction

end
