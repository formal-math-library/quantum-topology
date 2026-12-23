/-
Resolutions of pulled back functors, deformed by integral chains.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.Labels
import Canon.Lemmas.FurtherProofs.BlobAction.Resolution

/-!
# Deformation of resolutions

Let `π : P → K` be a monotone map with a section `σ`, and `L` a functor on `K`.  If the chains of a
part `S'` of `P` are deformed within a larger part `S` to their images under `σ ∘ π`, then the
resolution by `S` of the pullback of `L` is contractible in one more degree than the one by `S'`.

## Main results

* `FurtherProofs.BlobAction.contractsBelow_succ_of_homotopy`.
* `FurtherProofs.BlobAction.exists_homotopy_mapChains`: where the resolution of `L` need not be
  contractible, the one of the pullback is homotopy equivalent to it.
-/

noncomputable section

universe u v w

namespace FurtherProofs.BlobAction

open Finsupp OrderChains

variable {k : Type u} [CommRing k] {K P : Type v} [Preorder K] [Preorder P]
  {L : Coefficients.{u, v, w} k K} {π : P →o K} {S S' : Set P}

/-- Let `e` be an idempotent endomorphism of a complex that is homotopic to the identity in the
degrees below each number.  Then it is so in all degrees. -/
theorem exists_homotopy_of_forall {k : Type u} [CommRing k] {X : ℕ → Type*}
    [∀ n, AddCommGroup (X n)] [∀ n, Module k (X n)] (d : ∀ n, X (n + 1) →ₗ[k] X n)
    (hd : ∀ n x, d n (d (n + 1) x) = 0) (e : ∀ n, X n →ₗ[k] X n)
    (hde : ∀ n x, d n (e (n + 1) x) = e n (d n x)) (hee : ∀ n x, e n (e n x) = e n x)
    (h : ∀ m : ℕ, ∃ h : ∀ n, X n →ₗ[k] X (n + 1), (∀ x, d 0 (h 0 x) = x - e 0 x) ∧
      ∀ n < m, ∀ x, d (n + 1) (h (n + 1) x) + h n (d n x) = x - e (n + 1) x) :
    ∃ h : ∀ n, X n →ₗ[k] X (n + 1), (∀ x, d 0 (h 0 x) = x - e 0 x) ∧
      ∀ n x, d (n + 1) (h (n + 1) x) + h n (d n x) = x - e (n + 1) x := by
  choose h h0 h1 using h
  -- correct the homotopy degree by degree
  let c : ∀ n, X n →ₗ[k] X n := fun n => LinearMap.id - e n
  have hc : ∀ n x, c n x = x - e n x := fun n x => rfl
  have hcc : ∀ n x, c n (c n x) = c n x := fun n x => by
    rw [hc n (c n x), hc, map_sub, hee, sub_self, sub_zero]
  have hdc : ∀ n x, d n (c (n + 1) x) = c n (d n x) := fun n x => by
    rw [hc, hc, map_sub, hde]
  let H : ∀ n, X n →ₗ[k] X (n + 1) := fun n => Nat.rec (c 1 ∘ₗ h 0 0)
    (fun n H => c (n + 2) ∘ₗ h (n + 1) (n + 1) ∘ₗ (c (n + 1) - H ∘ₗ d n)) n
  have H0 (x : X 0) : H 0 x = c 1 (h 0 0 x) := rfl
  have H1 (n : ℕ) (x : X (n + 1)) :
    H (n + 1) x = c (n + 2) (h (n + 1) (n + 1) (c (n + 1) x - H n (d n x))) := rfl
  have hcH (n : ℕ) (x : X n) : c (n + 1) (H n x) = H n x := by
    cases n with
    | zero => rw [H0, hcc]
    | succ n => rw [H1, hcc]
  have hH0 (x : X 0) : d 0 (H 0 x) = c 0 x := by
    rw [H0, hdc, h0, ← hc, hcc]
  have step (n : ℕ) (x : X (n + 1)) (hx : d n (c (n + 1) x - H n (d n x)) = 0) :
      d (n + 1) (H (n + 1) x) + H n (d n x) = c (n + 1) x := by
    have h2 := h1 (n + 1) n n.lt_succ_self (c (n + 1) x - H n (d n x))
    rw [hx, map_zero, add_zero, ← hc] at h2
    rw [H1, hdc, h2, hcc, map_sub, hcc, hcH, sub_add_cancel]
  have hcyc (n : ℕ) : ∀ x, d n (c (n + 1) x - H n (d n x)) = 0 := by
    induction n with
    | zero => exact fun x => by rw [map_sub, hdc, hH0, sub_self]
    | succ n ih =>
      intro x
      have h2 := step n (d (n + 1) x) (ih _)
      rw [hd, map_zero, add_zero] at h2
      rw [map_sub, hdc, h2, sub_self]
  have key (n : ℕ) (x : X (n + 1)) := step n x (hcyc n x)
  exact ⟨H, hH0, key⟩

theorem Coefficients.comp_id (L : Coefficients.{u, v, w} k K) : L.comp OrderHom.id = L := rfl

theorem act_id_label (hS : S' ⊆ S) (n : ℕ) {V : P} {w₀ : K} (hw : w₀ ≤ π V) {m : ℕ} {l : List P}
    (hl : l ∈ listsOver π S' w₀ V m) (x : ∀ i, L.X i w₀) :
    act L π π S' S LinearMap.id n V n [] V (label L π S' w₀ n l V x) = label L π S w₀ n l V x := by
  have h := act_labelChain (L := L) (π₁ := π) (π₂ := π) (S₁ := S') (S₂ := S) (θ := LinearMap.id)
    (M := n) (V := V) (N := m) (e := 0) (n := n) le_rfl (fun m _ w₀ _ l hl =>
      single_mem_supported ℤ (1 : ℤ) (listsOver_mono hS le_rfl V m hl)) hw
    (single_mem_supported ℤ (1 : ℤ) hl) le_rfl rfl x
  rwa [labelChain_single, LinearMap.id_apply, labelChain_single] at h

/-- The inclusion of a resolution into the resolution by a larger set. -/
def inclusion (L : Coefficients.{u, v, w} k K) (π : P →o K) (hS : S' ⊆ S) (V : P) (m : ℕ∞) :
    NaturalMap (L.comp π) S' (U := Set.Iic V) (OrderHom.Subtype.val (Set.Iic V))
      ((L.comp π).resolution S) m where
  toFun n p := act L π π S' S LinearMap.id n p n [] p
  res_apply n p q h y := by
    refine LinearMap.congr_fun
      (f := (L.comp π).resChains S n h ∘ₗ act L π π S' S LinearMap.id n p.1 n [] p.1)
      (g := act L π π S' S LinearMap.id n q.1 n [] q.1 ∘ₗ (L.comp π).resChains S' n h)
      (chains_hom_ext fun m hm w₀ hw l hl x => ?_) y
    have h' : p.1 ≤ q.1 := h
    have hl' : l ∈ listsOver π S' w₀ q.1 m :=
      ⟨hl.1, hl.2.1, fun a ha => ⟨(hl.2.2 a ha).1, (hl.2.2 a ha).2.1.trans h', (hl.2.2 a ha).2.2⟩⟩
    have h1 := act_id_label hS n hw hl x
    have h2 := act_id_label hS n (hw.trans (π.monotone h')) hl' x
    have h3 := resChains_label (S := S') n h' hw
      (fun a ha => ⟨(hl.2.2 a ha).1, (hl.2.2 a ha).2.1⟩) x
    have h4 := resChains_label (S := S) n h' hw
      (fun a ha => ⟨hS (hl.2.2 a ha).1, (hl.2.2 a ha).2.1⟩) x
    exact ((congrArg _ h1).trans h4).trans (h2.symm.trans (congrArg _ h3.symm))
  d_apply n _ p y := dChains_act (θ := LinearMap.id) (N := n + 1) le_rfl (fun m _ w₀ _ l hl =>
    single_mem_supported ℤ (1 : ℤ) (listsOver_mono hS le_rfl p.1 m hl)) (fun _ => rfl) le_rfl y

/-- Let the resolution by `S'` be contractible below `m` on `S`, and let its inclusion into the
resolution by `S` be homotopic to `g` below `m` at `V`.  Then the identity of the latter is
homotopic to a map that factors through `g`. -/
theorem exists_homotopy_comp {V : P} {m : ℕ∞} (hS : S' ⊆ S)
    (hS' : ∀ q ≤ V, q ∈ S → ContractsBelow ((L.comp π).resolution S') q m)
    (g : ∀ n, (L.comp π).chains S' n V →ₗ[k] (L.comp π).chains S n V)
    (N : ∀ n, (L.comp π).chains S' n V →ₗ[k] (L.comp π).chains S (n + 1) V)
    (hN0 : ∀ y, (L.comp π).dChains S 0 V (N 0 y) =
      act L π π S' S LinearMap.id 0 V 0 [] V y - g 0 y)
    (hN1 : ∀ n : ℕ, (n : ℕ∞) < m → ∀ y, (L.comp π).dChains S (n + 1) V (N (n + 1) y) +
      N n ((L.comp π).dChains S' n V y) =
        act L π π S' S LinearMap.id (n + 1) V (n + 1) [] V y - g (n + 1) y) :
    ∃ r : ∀ n, (L.comp π).chains S n V →ₗ[k] (L.comp π).chains S' n V,
      (∀ n : ℕ, (n : ℕ∞) < m → ∀ x, (L.comp π).dChains S' n V (r (n + 1) x) =
        r n ((L.comp π).dChains S n V x)) ∧
      ∃ h : ∀ n, (L.comp π).chains S n V →ₗ[k] (L.comp π).chains S (n + 1) V,
        (∀ x, (L.comp π).dChains S 0 V (h 0 x) = x - g 0 (r 0 x)) ∧
        ∀ n : ℕ, (n : ℕ∞) < m → ∀ x, (L.comp π).dChains S (n + 1) V (h (n + 1) x) +
          h n ((L.comp π).dChains S n V x) = x - g (n + 1) (r (n + 1) x) := by
  let F := L.comp π
  have hU : ∀ ⦃p q : P⦄, p ∈ Set.Iic V → q ∈ S → q ≤ p → q ∈ Set.Iic V :=
    fun _ _ hp _ hq => hq.trans hp
  let i : Set.Iic V →o P := OrderHom.Subtype.val (Set.Iic V)
  let ι := inclusion L π hS V m
  have hι (n) (p : Set.Iic V) (x) : ι.toFun n p (F.coeff S' n p x) = F.coeff S n p x := by
    have h1 := act_id_label (L := L) hS n (V := p.1) le_rfl (nil_mem_listsOver π S' (π p.1) p.1)
      (Pi.single n (L.ofComp π n p.1 x))
    rwa [label_single, label_single] at h1
  obtain ⟨r, hr⟩ := exists_naturalMap (F := F) (f := i) (G := F.resolution S') (m := m) hU
    (fun n p => F.coeff S' n p) (fun n p q h x => F.resChains_coeff n h x)
    (fun n p x => F.dChains_coeff n x) fun q hq => hS' q q.2 hq
  -- the composite of the two maps is homotopic to the identity
  obtain ⟨K, -, K0, K1⟩ := exists_homotopy (F := F) (f := i) (G := F.resolution S) (m := m) hU
    ⟨fun n p => LinearMap.id, fun n p q h y => rfl, fun n _ p y => rfl⟩
    ⟨fun n p => ι.toFun n p ∘ₗ r.toFun n p, fun n p q h y =>
      (ι.res_apply n p q h _).trans (congrArg _ (r.res_apply n p q h y)), fun n hn p y =>
      (ι.d_apply n hn p _).trans (congrArg _ (r.d_apply n hn p y))⟩
    (fun n p x => ((congrArg _ (hr n p x)).trans (hι n p x)).symm)
    fun q hq => contractsBelow_of_mem F hq _
  let rV : ∀ n, F.chains S n V →ₗ[k] F.chains S' n V := fun n => r.toFun n ⊤
  let KV : ∀ n, F.chains S n V →ₗ[k] F.chains S (n + 1) V := fun n => K n ⊤
  have hrV (n : ℕ) (hn : (n : ℕ∞) < m) (y : F.chains S (n + 1) V) :
    F.dChains S' n V (rV (n + 1) y) = rV n (F.dChains S n V y) := r.d_apply n hn ⊤ y
  have hK0 (y : F.chains S 0 V) : F.dChains S 0 V (KV 0 y) =
    y - act L π π S' S LinearMap.id 0 V 0 [] V (rV 0 y) := K0 ⊤ y
  have hK1 (n : ℕ) (hn : (n : ℕ∞) < m) (y : F.chains S (n + 1) V) :
    F.dChains S (n + 1) V (KV (n + 1) y) + KV n (F.dChains S n V y) =
      y - act L π π S' S LinearMap.id (n + 1) V (n + 1) [] V (rV (n + 1) y) := K1 n hn ⊤ y
  have h0' (x : F.chains S 0 V) :
      F.dChains S 0 V (KV 0 x + N 0 (rV 0 x)) = x - g 0 (rV 0 x) := by
    rw [map_add, hK0, hN0, sub_add_sub_cancel]
  have h1' (n : ℕ) (hn : (n : ℕ∞) < m) (x : F.chains S (n + 1) V) :
      F.dChains S (n + 1) V (KV (n + 1) x + N (n + 1) (rV (n + 1) x)) +
        (KV n (F.dChains S n V x) + N n (rV n (F.dChains S n V x))) =
      x - g (n + 1) (rV (n + 1) x) := by
    rw [map_add, ← hrV n hn, add_add_add_comm, hK1 n hn, hN1 n hn, sub_add_sub_cancel]
  exact ⟨rV, hrV, fun n => KV n + N n ∘ₗ rV n, h0', h1'⟩

section Map

variable {P₁ P₂ P₃ : Type v} [Preorder P₁] [Preorder P₂] [Preorder P₃] {π₁ : P₁ →o K}
  {π₂ : P₂ →o K} {π₃ : P₃ →o K} {S₁ : Set P₁} {S₂ : Set P₂} {S₃ : Set P₃} {V₁ V₁' : P₁}
  {V₂ V₂' : P₂} {V₃ : P₃}

theorem map_mem_listsOver {f : P₁ →o P₂} (hf : ∀ a, π₁ a ≤ π₂ (f a)) (hS : ∀ a ∈ S₁, f a ∈ S₂)
    (hV : f V₁ ≤ V₂) {w₀ : K} {m : ℕ} {l : List P₁} (hl : l ∈ listsOver π₁ S₁ w₀ V₁ m) :
    map f (single l 1) ∈ supported ℤ ℤ (listsOver π₂ S₂ w₀ V₂ m) := by
  rw [map_single]
  refine single_mem_supported ℤ 1 ⟨hl.1.map f fun _ _ h => f.monotone h,
    (List.length_map f).trans hl.2.1, fun a ha => ?_⟩
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  obtain ⟨h1, h2, h3⟩ := hl.2.2 b hb
  exact ⟨hS b h1, (f.monotone h2).trans hV, h3.trans (hf b)⟩

variable (L π₁ π₂ S₁ S₂ V₁ V₂) in
/-- The map of labelled chains induced by a monotone map over `K`. -/
def mapChains (f : P₁ →o P₂) (n : ℕ) :
    (L.comp π₁).chains S₁ n V₁ →ₗ[k] (L.comp π₂).chains S₂ n V₂ :=
  act L π₁ π₂ S₁ S₂ (map f) n V₂ n [] V₁

theorem dChains_mapChains {f : P₁ →o P₂} (hf : ∀ a, π₁ a ≤ π₂ (f a)) (hS : ∀ a ∈ S₁, f a ∈ S₂)
    (hV : f V₁ ≤ V₂) (n : ℕ) (y : (L.comp π₁).chains S₁ (n + 1) V₁) :
    (L.comp π₂).dChains S₂ n V₂ (mapChains L π₁ π₂ S₁ S₂ V₁ V₂ f (n + 1) y) =
      mapChains L π₁ π₂ S₁ S₂ V₁ V₂ f n ((L.comp π₁).dChains S₁ n V₁ y) :=
  dChains_act (N := n + 1) ((hf V₁).trans (π₂.monotone hV))
    (fun _ _ _ _ _ hl => map_mem_listsOver hf hS hV hl) (fun _ => boundary_map f _) le_rfl y

theorem mapChains_label {f : P₁ →o P₂} (hf : ∀ a, π₁ a ≤ π₂ (f a)) (hS : ∀ a ∈ S₁, f a ∈ S₂)
    (hV : f V₁ ≤ V₂) (n : ℕ) {w₀ : K} (hw : w₀ ≤ π₁ V₁) {m : ℕ} {l : List P₁}
    (hl : l ∈ listsOver π₁ S₁ w₀ V₁ m) (x : ∀ i, L.X i w₀) :
    mapChains L π₁ π₂ S₁ S₂ V₁ V₂ f n (label L π₁ S₁ w₀ n l V₁ x) =
      label L π₂ S₂ w₀ n (l.map f) V₂ x := by
  have h := act_labelChain (L := L) (M := n) (e := 0) (N := m) ((hf V₁).trans (π₂.monotone hV))
    (fun _ _ _ _ _ hl => map_mem_listsOver hf hS hV hl) hw (single_mem_supported ℤ (1 : ℤ) hl)
    le_rfl rfl x
  rwa [labelChain_single, map_single, labelChain_single] at h

theorem mapChains_coeff {f : P₁ →o P₂} (hf : ∀ a, π₁ a ≤ π₂ (f a)) (hS : ∀ a ∈ S₁, f a ∈ S₂)
    (hV : f V₁ ≤ V₂) (n : ℕ) (x : L.X n (π₁ V₁)) :
    mapChains L π₁ π₂ S₁ S₂ V₁ V₂ f n ((L.comp π₁).coeff S₁ n V₁ x) =
      (L.comp π₂).coeff S₂ n V₂ (L.res n ((hf V₁).trans (π₂.monotone hV)) x) := by
  have h := mapChains_label (L := L) hf hS hV n le_rfl (nil_mem_listsOver π₁ S₁ (π₁ V₁) V₁)
    (Pi.single n x)
  rw [List.map_nil, label_nil n ((hf V₁).trans (π₂.monotone hV)), Pi.single_eq_same] at h
  exact (congrArg _ (label_single (L := L) (π := π₁) n V₁ x).symm).trans h

theorem resChains_mapChains {f : P₁ →o P₂} (hf : ∀ a, π₁ a ≤ π₂ (f a)) (hS : ∀ a ∈ S₁, f a ∈ S₂)
    (hV : f V₁ ≤ V₂) (hV' : f V₁' ≤ V₂') (h₁ : V₁ ≤ V₁') (h₂ : V₂ ≤ V₂') (n : ℕ)
    (y : (L.comp π₁).chains S₁ n V₁) :
    (L.comp π₂).resChains S₂ n h₂ (mapChains L π₁ π₂ S₁ S₂ V₁ V₂ f n y) =
      mapChains L π₁ π₂ S₁ S₂ V₁' V₂' f n ((L.comp π₁).resChains S₁ n h₁ y) := by
  refine LinearMap.congr_fun
    (f := (L.comp π₂).resChains S₂ n h₂ ∘ₗ mapChains L π₁ π₂ S₁ S₂ V₁ V₂ f n)
    (g := mapChains L π₁ π₂ S₁ S₂ V₁' V₂' f n ∘ₗ (L.comp π₁).resChains S₁ n h₁)
    (chains_hom_ext fun m hm w₀ hw l hl x => ?_) y
  have hl' : l ∈ listsOver π₁ S₁ w₀ V₁' m := ⟨hl.1, hl.2.1, fun a ha =>
    ⟨(hl.2.2 a ha).1, (hl.2.2 a ha).2.1.trans h₁, (hl.2.2 a ha).2.2⟩⟩
  refine (congrArg _ (mapChains_label hf hS hV n hw hl x)).trans (.trans ?_
    (congrArg (mapChains L π₁ π₂ S₁ S₂ V₁' V₂' f n) (resChains_label n h₁ hw
      (fun a ha => ⟨(hl.2.2 a ha).1, (hl.2.2 a ha).2.1⟩) x).symm))
  refine (resChains_label n h₂ (hw.trans ((hf V₁).trans (π₂.monotone hV))) (fun b hb => ?_) x).trans
    (mapChains_label hf hS hV' n (hw.trans (π₁.monotone h₁)) hl' x).symm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  exact ⟨hS a (hl.2.2 a ha).1, (f.monotone (hl.2.2 a ha).2.1).trans hV⟩

/-- Chain maps act by chain maps. -/
theorem dChains_act_of_mem {θ : (List P₁ →₀ ℤ) →ₗ[ℤ] List P₂ →₀ ℤ} {N : ℕ} (hV : π₁ V₁ ≤ π₂ V₂)
    (hθ : ∀ m ≤ N, ∀ w₀ ≤ π₁ V₁, ∀ l ∈ listsOver π₁ S₁ w₀ V₁ m,
      θ (single l 1) ∈ supported ℤ ℤ (listsOver π₂ S₂ w₀ V₂ m) ∧
      boundary (θ (single l 1)) = θ (boundary (single l 1))) {n : ℕ} (hn : n + 1 ≤ N)
    (y : (L.comp π₁).chains S₁ (n + 1) V₁) :
    (L.comp π₂).dChains S₂ n V₂ (act L π₁ π₂ S₁ S₂ θ (n + 1) V₂ (n + 1) [] V₁ y) =
      act L π₁ π₂ S₁ S₂ θ n V₂ n [] V₁ ((L.comp π₁).dChains S₁ n V₁ y) := by
  refine LinearMap.congr_fun
    (f := (L.comp π₂).dChains S₂ n V₂ ∘ₗ act L π₁ π₂ S₁ S₂ θ (n + 1) V₂ (n + 1) [] V₁)
    (g := act L π₁ π₂ S₁ S₂ θ n V₂ n [] V₁ ∘ₗ (L.comp π₁).dChains S₁ n V₁)
    (chains_hom_ext fun m hm w₀ hw l hl x => ?_) y
  have hθ' := fun m hm w₀ hw l hl => (hθ m hm w₀ hw l hl).1
  exact (dChains_act_label (e := 0) hV hθ' (hm.trans hn) rfl hw hl x).trans
    ((hθ m (hm.trans hn) w₀ hw l hl).2 ▸
      (act_dChains_label (e := 0) hV hθ' (hm.trans hn) rfl hw hl x).symm)

theorem mapChains_mapChains {f : P₁ →o P₂} (hf : ∀ a, π₁ a ≤ π₂ (f a)) (hS : ∀ a ∈ S₁, f a ∈ S₂)
    (hV : f V₁ ≤ V₂) {g : P₂ →o P₃} (hg : ∀ a, π₂ a ≤ π₃ (g a)) (hS' : ∀ a ∈ S₂, g a ∈ S₃)
    (hV' : g V₂ ≤ V₃) (n : ℕ) (y : (L.comp π₁).chains S₁ n V₁) :
    mapChains L π₂ π₃ S₂ S₃ V₂ V₃ g n (mapChains L π₁ π₂ S₁ S₂ V₁ V₂ f n y) =
      mapChains L π₁ π₃ S₁ S₃ V₁ V₃ (g.comp f) n y := by
  have h := act_act (N := n) ((hf V₁).trans (π₂.monotone hV)) ((hg V₂).trans (π₃.monotone hV'))
    (fun _ _ _ _ _ hl => map_mem_listsOver hf hS hV hl)
    (fun _ _ _ _ _ hl => map_mem_listsOver hg hS' hV' hl) le_rfl y
  rwa [show map g ∘ₗ map f = map (g.comp f) from LinearMap.ext fun z => map_map f g z] at h

theorem mapChains_id {V : P} (n : ℕ) (y : (L.comp π).chains S n V) :
    mapChains L π π S S V V OrderHom.id n y = y := by
  refine LinearMap.congr_fun (f := mapChains L π π S S V V OrderHom.id n) (g := LinearMap.id)
    (chains_hom_ext fun m hm w₀ hw l hl x => ?_) y
  have h : map (OrderHom.id : P →o P) = LinearMap.id := OrderChains.hom_ext fun l => by
    rw [map_single]
    exact congrArg (single · 1) l.map_id
  rw [mapChains, h]
  exact act_id_label subset_rfl n hw hl x

end Map

section Section

variable {σ : K →o P} (hσ : ∀ v, π (σ v) = v) {V : P} (hV : σ (π V) ≤ V) {S₀ : Set K}
  (hσS : ∀ v ∈ S₀, σ v ∈ S)
include hσ hV hσS

/-- Let the chains of `S'` be deformed within `S` to their images under `σ ∘ π`, and the resolution
by `S'` be contractible below `m` on `S`.  Then the identity of the resolution by `S` is homotopic
below `m` to a map that factors through the resolution of `L`. -/
theorem exists_homotopy_section (hS : S' ⊆ S) (hπS : ∀ a ∈ S', π a ∈ S₀) {m : ℕ}
    {θ : (List P →₀ ℤ) →ₗ[ℤ] List P →₀ ℤ} (hθ : ∀ j ≤ m, ∀ w₀, ∀ l ∈ listsOver π S' w₀ V j,
      θ (single l 1) ∈ supported ℤ ℤ (listsOver π S w₀ V (j + 1)) ∧
      boundary (θ (single l 1)) + θ (boundary (single l 1)) =
        single l 1 - map (σ.comp π) (single l 1))
    (hS' : ∀ q ≤ V, q ∈ S → ContractsBelow ((L.comp π).resolution S') q m) :
    ∃ r : ∀ n, (L.comp π).chains S n V →ₗ[k] (L.comp OrderHom.id).chains S₀ n (π V),
      (∀ n < m, ∀ x, (L.comp OrderHom.id).dChains S₀ n (π V) (r (n + 1) x) =
        r n ((L.comp π).dChains S n V x)) ∧
      ∃ h : ∀ n, (L.comp π).chains S n V →ₗ[k] (L.comp π).chains S (n + 1) V,
        (∀ x, (L.comp π).dChains S 0 V (h 0 x) =
          x - mapChains L OrderHom.id π S₀ S (π V) V σ 0 (r 0 x)) ∧
        ∀ n < m, ∀ x, (L.comp π).dChains S (n + 1) V (h (n + 1) x) +
          h n ((L.comp π).dChains S n V x) =
            x - mapChains L OrderHom.id π S₀ S (π V) V σ (n + 1) (r (n + 1) x) := by
  let p := mapChains L π OrderHom.id S' S₀ V (π V) π
  have hsp (n : ℕ) (y) : mapChains L OrderHom.id π S₀ S (π V) V σ n (p n y) =
      act L π π S' S (map (σ.comp π)) n V n [] V y :=
    mapChains_mapChains (π₂ := OrderHom.id) (fun a => le_refl (π a)) hπS (le_refl (π V))
      (fun v => (hσ v).ge) hσS hV n y
  have hid : ∀ (m : ℕ) w₀, ∀ l ∈ listsOver π S' w₀ V m,
      LinearMap.id (R := ℤ) (single l (1 : ℤ)) ∈ supported ℤ ℤ (listsOver π S w₀ V m) :=
    fun m w₀ l hl => single_mem_supported ℤ 1 (listsOver_mono hS le_rfl V m hl)
  have hσπ : ∀ (m : ℕ) w₀, ∀ l ∈ listsOver π S' w₀ V m,
      map (σ.comp π) (single l (1 : ℤ)) ∈ supported ℤ ℤ (listsOver π S w₀ V m) :=
    fun m w₀ l hl => map_mem_listsOver (f := σ.comp π) (fun a => (hσ (π a)).ge)
      (fun a ha => hσS _ (hπS a ha)) hV hl
  obtain ⟨r, hr, h, h0, h1⟩ := exists_homotopy_comp (m := m) hS hS'
    (fun n => mapChains L OrderHom.id π S₀ S (π V) V σ n ∘ₗ p n)
    (fun n => act L π π S' S θ (n + 1) V n [] V) (fun y => by
      have hnil (w₀ : K) := nil_mem_listsOver π S' w₀ V
      refine (dChains_act_zero (θ := θ) (f := LinearMap.id) (g := map (σ.comp π)) le_rfl
        (fun w₀ _ => (hθ 0 m.zero_le w₀ [] (hnil w₀)).1) (fun w₀ _ => hid 0 w₀ [] (hnil w₀))
        (fun w₀ _ => hσπ 0 w₀ [] (hnil w₀)) ?_ y).trans (congrArg _ (hsp 0 y).symm)
      have := (hθ 0 m.zero_le (π V) [] (hnil _)).2
      rwa [boundary_single, faces, map_zero, add_zero] at this) fun n hn y =>
    (dChains_act_add_act (N := m) (θ := θ) (f := LinearMap.id) (g := map (σ.comp π)) le_rfl
      (fun j hj w₀ _ l hl => (hθ j hj w₀ l hl).1) (fun j _ w₀ _ l hl => hid j w₀ l hl)
      (fun j _ w₀ _ l hl => hσπ j w₀ l hl) (fun j hj w₀ _ l hl => (hθ j hj w₀ l hl).2)
      (by exact_mod_cast hn) y).trans (congrArg _ (hsp (n + 1) y).symm)
  refine ⟨fun n => p n ∘ₗ r n, fun n hn x => ?_, h, h0, fun n hn => h1 n (by exact_mod_cast hn)⟩
  exact (dChains_mapChains (π₂ := OrderHom.id) (fun a => le_refl (π a)) hπS (le_refl (π V)) n
    _).trans (congrArg _ (hr n (by exact_mod_cast hn) x))

/-- **One more degree.**  If moreover the resolution of `L` is contractible, then the resolution of
the pullback by `S` is contractible below `m + 1`. -/
theorem contractsBelow_succ_of_homotopy (h₀ : ContractsBelow (L.resolution S₀) (π V) ⊤)
    (hS : S' ⊆ S) (hπS : ∀ a ∈ S', π a ∈ S₀) {m : ℕ} {θ : (List P →₀ ℤ) →ₗ[ℤ] List P →₀ ℤ}
    (hθ : ∀ j ≤ m, ∀ w₀, ∀ l ∈ listsOver π S' w₀ V j,
      θ (single l 1) ∈ supported ℤ ℤ (listsOver π S w₀ V (j + 1)) ∧
      boundary (θ (single l 1)) + θ (boundary (single l 1)) =
        single l 1 - map (σ.comp π) (single l 1))
    (hS' : ∀ q ≤ V, q ∈ S → ContractsBelow ((L.comp π).resolution S') q m) :
    ContractsBelow ((L.comp π).resolution S) V (m + 1) := by
  obtain ⟨r, hr, h, h0, h1⟩ := exists_homotopy_section hσ hV hσS hS hπS hθ hS'
  rw [← L.comp_id] at h₀
  obtain ⟨c, c0, c1⟩ := h₀
  let c : ∀ n, (L.comp OrderHom.id).chains S₀ n (π V) →ₗ[k]
    (L.comp OrderHom.id).chains S₀ (n + 1) (π V) := c
  let s := mapChains L OrderHom.id π S₀ S (π V) V σ
  have hds (n : ℕ) (y) : (L.comp π).dChains S n V (s (n + 1) y) =
      s n ((L.comp OrderHom.id).dChains S₀ n (π V) y) :=
    dChains_mapChains (π₁ := OrderHom.id) (fun v => (hσ v).ge) hσS hV n y
  have c0 (y) : (L.comp OrderHom.id).dChains S₀ 0 (π V) (c 0 y) = y := c0 (by simp) y
  have c1 (n : ℕ) (y) : (L.comp OrderHom.id).dChains S₀ (n + 1) (π V) (c (n + 1) y) +
      c n ((L.comp OrderHom.id).dChains S₀ n (π V) y) = y := c1 n (by simp) y
  have h0' (x) : (L.comp π).dChains S 0 V (h 0 x + s 1 (c 0 (r 0 x))) = x := by
    rw [map_add, h0, hds, c0, sub_add_cancel]
  have h1' (n : ℕ) (hn : n < m) (x) :
      (L.comp π).dChains S (n + 1) V (h (n + 1) x + s (n + 2) (c (n + 1) (r (n + 1) x))) +
        (h n ((L.comp π).dChains S n V x) + s (n + 1) (c n (r n ((L.comp π).dChains S n V x)))) =
      x := by
    rw [map_add, add_add_add_comm, h1 n hn, hds, ← map_add, ← hr n hn, c1, sub_add_cancel]
  exact ⟨fun n => h n + s (n + 1) ∘ₗ c n ∘ₗ r n, fun _ => h0', fun n hn => h1' n
    (by exact_mod_cast lt_of_succ_lt_add_one hn)⟩

/-- If chains are deformed and resolutions contractible up to each degree, then the resolution of
the pullback is homotopy equivalent to the one of `L`. -/
theorem exists_homotopy_mapChains (hπS : ∀ a ∈ S, π a ∈ S₀)
    (h : ∀ m : ℕ, ∃ S' ⊆ S, (∃ θ : (List P →₀ ℤ) →ₗ[ℤ] List P →₀ ℤ,
      ∀ j ≤ m, ∀ w₀, ∀ l ∈ listsOver π S' w₀ V j,
        θ (single l 1) ∈ supported ℤ ℤ (listsOver π S w₀ V (j + 1)) ∧
        boundary (θ (single l 1)) + θ (boundary (single l 1)) =
          single l 1 - map (σ.comp π) (single l 1)) ∧
      ∀ q ≤ V, q ∈ S → ContractsBelow ((L.comp π).resolution S') q m) :
    ∃ h : ∀ n, (L.comp π).chains S n V →ₗ[k] (L.comp π).chains S (n + 1) V,
      (∀ x, (L.comp π).dChains S 0 V (h 0 x) =
        x - mapChains L π π S S V V (σ.comp π) 0 x) ∧
      ∀ n x, (L.comp π).dChains S (n + 1) V (h (n + 1) x) + h n ((L.comp π).dChains S n V x) =
        x - mapChains L π π S S V V (σ.comp π) (n + 1) x := by
  have hf : ∀ a, π a ≤ π (σ (π a)) := fun a => (hσ (π a)).ge
  have hfS : ∀ a ∈ S, σ (π a) ∈ S := fun a ha => hσS _ (hπS a ha)
  have hff : (σ.comp π).comp (σ.comp π) = σ.comp π :=
    OrderHom.ext _ _ (funext fun a => congrArg σ (hσ (π a)))
  let e := mapChains L π π S S V V (σ.comp π)
  let s := mapChains L OrderHom.id π S₀ S (π V) V σ
  have hde (n : ℕ) (x) : (L.comp π).dChains S n V (e (n + 1) x) =
      e n ((L.comp π).dChains S n V x) := dChains_mapChains (f := σ.comp π) hf hfS hV n x
  have hee (n : ℕ) (x) : e n (e n x) = e n x :=
    (mapChains_mapChains (f := σ.comp π) (g := σ.comp π) hf hfS hV hf hfS hV n x).trans
      (by rw [hff])
  have hes (n : ℕ) (y) : e n (s n y) = s n y :=
    (mapChains_mapChains (π₁ := OrderHom.id) (f := σ) (g := σ.comp π) (fun v => (hσ v).ge) hσS hV
      hf hfS hV n y).trans (by
        rw [show (σ.comp π).comp σ = σ from OrderHom.ext _ _ (funext fun v => congrArg σ (hσ v))])
  refine exists_homotopy_of_forall (fun n => (L.comp π).dChains S n V)
    (fun n x => (L.comp π).dChains_d n V x) e hde hee fun m => ?_
  obtain ⟨S', hS, ⟨θ, hθ⟩, hS'⟩ := h m
  obtain ⟨r, -, h, h0, h1⟩ :=
    exists_homotopy_section hσ hV hσS hS (fun a ha => hπS a (hS ha)) hθ hS'
  let h : ∀ n, (L.comp π).chains S n V →ₗ[k] (L.comp π).chains S (n + 1) V := h
  have h0' (x) : (L.comp π).dChains S 0 V (h 0 x - e 1 (h 0 x)) = x - e 0 x := by
    rw [map_sub, hde, h0, map_sub, hes]
    abel
  have h1' (n : ℕ) (hn : n < m) (x) : (L.comp π).dChains S (n + 1) V
      (h (n + 1) x - e (n + 2) (h (n + 1) x)) + (h n ((L.comp π).dChains S n V x) -
        e (n + 1) (h n ((L.comp π).dChains S n V x))) = x - e (n + 1) x := by
    rw [map_sub, hde, sub_add_sub_comm, h1 n hn, ← map_add, h1 n hn, map_sub, hes]
    abel
  exact ⟨fun n => h n - e (n + 1) ∘ₗ h n, h0', h1'⟩

end Section

end FurtherProofs.BlobAction

end
