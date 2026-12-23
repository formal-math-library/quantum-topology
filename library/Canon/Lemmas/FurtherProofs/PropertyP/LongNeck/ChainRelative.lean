/-
The signs of chains of halves, if some letters have given signs.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ChainSigns
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetRelative

/-!
# Chains with letters of given signs

The signs of chains of halves are products of signs of their letters.  If the relative signs of the
solutions on some letters are known, then the signs of these letters can be chosen accordingly.

## Main definition

* `FurtherProofs.PropertyP.NetPiece.HasNets`: the nets of solutions with the same limits.

## Main result

* `FurtherProofs.PropertyP.SolvedChain.exists_signs_mul_eq`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {ϑ N K : Type} [Fintype ϑ]

/-- All solutions on the halves `p` and `q` with the same limits at their common ends are glued over
one three-manifold, and the glued solutions have signs. -/
def NetPiece.HasNets (U : Ultrafilter ℝ) (r r' : ℝ≥0) {α β : Type} [Fintype α] [Fintype β]
    {E : α → Type} (p : ∀ a, NetPiece ϑ N (E a) K) (q : β → NetPiece ϑ N ℤˣ K)
    (μ : (Σ a, E a) → β × ℤˣ) : Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) S)
    (_ : MulAction (Fin 2 → ℤˣ) S) (_ : IsManifold (𝓡 3) ∞ S) (_ : MeasurableSpace S)
    (_ : BorelSpace S) (_ : Nonempty S) (F : Fin 3 → (y : S) → TangentSpace (𝓡 3) y)
    (A : S → Matrix (Fin 4) (Fin 4) ℝ) (c : S → ℍ[ℝ]) (φ : ∀ a, (p a).slices → S)
    (φ' : ∀ b, (q b).slices → S),
    (∀ a e y, φ a ((p a).copy e y) = φ' (μ ⟨a, e⟩).1 ((q _).copy (μ ⟨a, e⟩).2 y)) ∧
    ∀ (v : ∀ a, (p a).solutions) (v' : ∀ b, (q b).solutions),
      (∀ a e, (p a).point (v a) e = (q _).point (v' (μ ⟨a, e⟩).1) (μ ⟨a, e⟩).2) →
      ∃ (s : ℤˣ) (L : SolvedHalf ϑ F A c)
        (R : SolvedHalf ϑ (fun i y => -F i y) (fun y => -A y) c) (j : _) (g : _) (j' : _) (g' : _),
        L.IsSum (fun a => (p a).solved r (v a)) φ j g ∧
        R.IsSum (fun b => (q b).solved r' (v' b)) φ' j' g' ∧
        (∃ (hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ)
          (Q : SliceTerm hF pairTwist) (V : Set S), L.IsRegular Q V) ∧
        (∃ (hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i y => -F i y) univ)
          (Q : SliceTerm hF pairTwist) (V : Set S), R.IsRegular Q V) ∧ L.Glues R ∧
        SolvedHalf.HasSign U L R s

/-- The signs in `NetPiece.exists_forall_number_eq` are those of nets over one three-manifold. -/
theorem NetPiece.hasNets {α β S : Type} [Fintype α] [Fintype β] {E : α → Type}
    {p : ∀ a, NetPiece ϑ N (E a) K} {q : β → NetPiece ϑ N ℤˣ K} {r r' : ℝ≥0} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S] [MulAction (Fin 2 → ℤˣ) S] [IsManifold (𝓡 3) ∞ S]
    [MeasurableSpace S] [BorelSpace S] [Nonempty S] {F : Fin 3 → (y : S) → TangentSpace (𝓡 3) y}
    {A : S → Matrix (Fin 4) (Fin 4) ℝ} {c : S → ℍ[ℝ]} {φ : ∀ a, (p a).slices → S}
    {φ' : ∀ b, (q b).slices → S} {μ : (Σ a, E a) → β × ℤˣ} {U : Ultrafilter ℝ}
    {s : (∀ a, (p a).solutions) → (∀ b, (q b).solutions) → ℤ}
    (hφ : ∀ a e y, φ a ((p a).copy e y) = φ' (μ ⟨a, e⟩).1 ((q _).copy (μ ⟨a, e⟩).2 y))
    (h : ∀ v v', (∀ a e, (p a).point (v a) e = (q _).point (v' (μ ⟨a, e⟩).1) (μ ⟨a, e⟩).2) →
      (s v v' = 1 ∨ s v v' = -1) ∧ ∃ (L : SolvedHalf ϑ F A c)
        (R : SolvedHalf ϑ (fun i y => -F i y) (fun y => -A y) c) (j : _) (g : _) (j' : _) (g' : _),
        L.IsSum (fun a => (p a).solved r (v a)) φ j g ∧
        R.IsSum (fun b => (q b).solved r' (v' b)) φ' j' g' ∧
        (∃ (hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ)
          (Q : SliceTerm hF pairTwist) (V : Set S), L.IsRegular Q V) ∧
        (∃ (hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i y => -F i y) univ)
          (Q : SliceTerm hF pairTwist) (V : Set S), R.IsRegular Q V) ∧ L.Glues R ∧
        SolvedHalf.HasSign U L R (s v v')) : NetPiece.HasNets U r r' p q μ := by
  refine ⟨S, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, F, A, c, φ, φ', hφ, fun v v' hv => ?_⟩
  obtain ⟨hs, h⟩ := h v v' hv
  obtain ⟨u, hu⟩ := Int.isUnit_iff.2 hs
  exact ⟨u, hu ▸ h⟩

namespace SolvedChain

open LabelledHalf

variable [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N]
  [CompactSpace N] [T2Space N] [Nonempty N] {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ} {V : Set N} {r r' : ℝ≥0}
  {U : Ultrafilter ℝ} {X κ D : Type} {ι E : X → Type} [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
  [∀ x, Fintype (E x)] {η : ∀ x, E x ≃ ι x × ℤˣ} {o : ∀ x, NetPiece ϑ N (E x) K}
  {p : κ → NetPiece ϑ N ℤˣ K} {t : D → NetPiece ϑ N ℤˣ K} {d₀ : ∀ x, ι x × ℤˣ → D}
  {d : κ → ℤˣ → D} {T : D → NeckTerm hf K} {A : D → N → Matrix (Fin 4) (Fin 4) ℝ} {c : D → N → ℍ[ℝ]}
  {u : X → ℝ} {u₁ : κ → ℝ} {u₂ : D → ℝ} {J : Set κ} {δ : ∀ k, (p k).solutions → ℤ}

/-- **The signs of chains** are products of signs `ε` of the letters and a sign `ζ` of the first
half.  For the letters in `J` the products of two signs `ε` are those of the given signs `δ`. -/
theorem exists_signs_mul_eq {hft : IsTwist f pairTwist} (hT : ∀ d, (T d).term.IsLoopSum hft V)
    (ho : ∀ x, (o x).IsRegular r (fun e => (η x e).2) (fun e => T (d₀ x (η x e))) V (u x))
    (hoe : ∀ x, (o x).HasEnds f (fun e => (η x e).2) (fun e => A (d₀ x (η x e)))
      fun e => c (d₀ x (η x e)))
    (hp : ∀ k, (p k).IsRegular r (fun s => -s) (fun s => T (d k s)) V (u₁ k))
    (hpe : ∀ k, (p k).HasEnds f (fun s => -s) (fun s => A (d k s)) fun s => c (d k s))
    (ht : ∀ d, (t d).IsRegular r' (fun s => -s) (fun _ => T d) V (u₂ d))
    (hte : ∀ d, (t d).HasEnds f (fun s => -s) (fun _ => A d) fun _ => c d)
    (τ : ∀ d, K ≃ (t d).solutions) (hτ : ∀ d x, (t d).point (τ d x) = fun _ => x)
    (hU : (U : Filter ℝ) ≤ atTop) (hJ : ∀ k ∈ J, (p k).HasSigns (δ k))
    (hs : ∀ x (m : ι x → ℕ) (k : (Σ i, Fin (m i)) → κ) (b : (Σ i, Fin (m i + 1)) → D),
      (∀ e, b (chainJoint (η x) m ⟨none, e⟩).1 = d₀ x (η x e)) →
      (∀ a s, b (chainJoint (η x) m ⟨some a, s⟩).1 = d (k a) s) →
      NetPiece.HasNets U r r' (NetPiece.chain (o x) fun a => p (k a)) (fun i => t (b i))
        (chainJoint (η x) m)) :
    ∃ (ε : (Σ k, (p k).solutions) → ℤˣ) (ζ : (Σ x, (o x).solutions) → ℤˣ),
      (∀ x v (w : ι x → List (Σ k, (p k).solutions)),
        (∀ i, Leads (point p d) (d₀ x (i, 1), (o x).point v ((η x).symm (i, 1))) (w i)
          (d₀ x (i, -1), (o x).point v ((η x).symm (i, -1)))) →
        (∀ i, ∀ c ∈ w i, ∃ w, Leads (point p d) (point p d c (-1)) w (point p d c 1)) →
        HasNetSign U (wordLeft (fun c => (p c.1).labelled r c.2) (point p d)
            (((o x).labelled r v).map (η x)) (fun i => (d₀ x i, (o x).point v ((η x).symm i)))
              wordLabel w)
          (wordRight (fun q => (t q.1).labelled r' (τ q.1 q.2)) (point p d)
            (fun i => (d₀ x i, (o x).point v ((η x).symm i))) wordLabel w)
          (ζ ⟨x, v⟩ * ∏ i, ((w i).map ε).prod : ℤˣ)) ∧
      (∀ x (C : SolvedChain (η x) (o x) p t (d₀ x) d),
        (∀ a, ∃ w, Leads (point p d) (point p d ⟨_, C.left (some a)⟩ (-1)) w
          (point p d ⟨C.letter a, C.left (some a)⟩ 1)) →
        ∀ s : ℤ, C.HasSign U r r' s →
          s = (ζ ⟨x, C.left none⟩ *
            ∏ a : Σ i, Fin (C.length i), ε ⟨C.letter a, C.left (some a)⟩ : ℤˣ)) ∧
      ∀ k ∈ J, ∀ z z', (p k).point z = (p k).point z' →
        (ε ⟨k, z⟩ * ε ⟨k, z'⟩ : ℤ) = δ k z * δ k z' := by
  classical
  have h1 : ∀ x (C : SolvedChain (η x) (o x) p t (d₀ x) d), ∃ s : ℤˣ, C.HasSign U r r' s :=
    fun x C => by
      obtain ⟨S, _, _, _, _, _, _, _, F, B, b, φ, φ', hφ, H⟩ :=
        hs x C.length C.letter C.tube C.tube_rest C.tube_letter
      obtain ⟨s, hs⟩ := H C.left C.right C.point_eq
      exact ⟨s, NetPiece.hasNetSign hφ hs⟩
  obtain ⟨ε, ζ, h0, h2⟩ := exists_signs hT ho hoe hp hpe ht hte τ hτ hU h1
  -- the letters which occur in chains
  let Q : (Σ k, (p k).solutions) → Prop := fun c =>
    ∃ w, Leads (point p d) (point p d c (-1)) w (point p d c 1)
  let P : (Σ k, (p k).solutions) → Prop := fun c =>
    ∃ x, ∃ (C : SolvedChain (η x) (o x) p t (d₀ x) d) (a : Σ i, Fin (C.length i)),
      (∀ a, Q ⟨C.letter a, C.left (some a)⟩) ∧ ⟨C.letter a, C.left (some a)⟩ = c
  have h3 : ∀ k ∈ J, ∀ z z', (p k).point z = (p k).point z' → P ⟨k, z⟩ →
      P ⟨k, z'⟩ ∧ (ε ⟨k, z⟩ * ε ⟨k, z'⟩ : ℤ) = δ k z * δ k z' := by
    rintro k hk z z' hz ⟨x, C, a, hC, h⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h
    -- the chain with the other solution
    let v₁ : ∀ a, (NetPiece.chain (o x) (fun a => p (C.letter a)) a).solutions :=
      update C.left (some a) z'
    have h4 : v₁ (some a) = z' := update_self ..
    have h5 : ∀ a' ≠ some a, v₁ a' = C.left a' := fun a' ha => update_of_ne ha ..
    have h6 : ∀ a', (NetPiece.chain (o x) (fun a => p (C.letter a)) a').point (C.left a') =
        (NetPiece.chain (o x) (fun a => p (C.letter a)) a').point (v₁ a') := fun a' => by
      rcases eq_or_ne a' (some a) with rfl | ha
      · exact hz.trans (congrArg _ h4.symm)
      · rw [h5 a' ha]
    let C₁ : SolvedChain (η x) (o x) p t (d₀ x) d :=
      { C with
        left := v₁
        point_eq := fun a' e => (congrFun (h6 a') e).symm.trans (C.point_eq a' e) }
    have h7 : ∀ a', Q ⟨C.letter a', v₁ (some a')⟩ := fun a' => by
      have h7 : point p d ⟨C.letter a', v₁ (some a')⟩ = point p d ⟨_, C.left (some a')⟩ :=
        funext fun s => congrArg (Prod.mk _) (congrFun (h6 (some a')) s).symm
      simp only [Q, h7]
      exact hC a'
    refine ⟨⟨x, C₁, a, h7, congrArg (Sigma.mk _) h4⟩, ?_⟩
    -- the signs of both chains
    obtain ⟨S, _, _, _, _, _, _, _, F, B, b, φ, φ', hφ, H⟩ :=
      hs x C.length C.letter C.tube C.tube_rest C.tube_letter
    obtain ⟨s, hs⟩ := H C.left C.right C.point_eq
    obtain ⟨s₁, hs₁⟩ := H v₁ C.right C₁.point_eq
    have h8 := h2 x C hC s (NetPiece.hasNetSign hφ hs)
    have h9 := h2 x C₁ h7 s₁ (NetPiece.hasNetSign hφ hs₁)
    obtain ⟨L, R, j, g, j', g', hL, hR, ⟨hF, Q₁, W, hL'⟩, ⟨hF', Q₂, W', hR'⟩, hG, hs⟩ := hs
    obtain ⟨L₁, R₁, j₁, g₁, j₁', g₁', hL₁, hR₁, ⟨_, _, _, hL₁'⟩, ⟨_, _, _, hR₁'⟩, hG₁, hs₁⟩ := hs₁
    have h10 : ∀ a', ∃ (σ : _) (T : _) (u : ℝ), (NetPiece.chain (o x) (fun a => p (C.letter a))
        a').IsRegular r σ (hf := hf) T V u
      | none => ⟨_, _, _, ho x⟩
      | some a' => ⟨_, _, _, hp _⟩
    choose σ T' u' h10 using h10
    let γ : ∀ a', (NetPiece.chain (o x) (fun a => p (C.letter a)) a').solutions → ℤ :=
      update (fun _ _ => 1) (some a) (δ (C.letter a))
    have h11 : γ (some a) = δ (C.letter a) := update_self ..
    have h12 : ∀ a' ≠ some a, γ a' = fun _ => 1 := fun a' ha => update_of_ne ha ..
    have h13 := NetPiece.mul_eq_prod (ε := γ) (v := C.left) (v₁ := v₁) hU h10 (fun a' => by
      rcases eq_or_ne a' (some a) with rfl | ha
      · refine .inr ⟨?_, h6 _⟩
        rw [h11]
        exact hJ _ hk
      · exact .inl (h5 a' ha).symm) (fun a' z => by
      rcases eq_or_ne a' (some a) with rfl | ha
      · rw [h11]
        exact (hJ _ hk).eq_one_or z
      · exact .inl (congrFun (h12 a' ha) z)) hL hL₁ hR hR₁ hL' hL₁' hR' hR₁' hG hG₁ hs hs₁
    rw [Finset.prod_eq_single (some a) (fun a' _ ha => by simp only [h12 a' ha, mul_one])
      fun ha => (ha (Finset.mem_univ _)).elim, h11, h4] at h13
    refine Eq.trans ?_ h13
    have h14 : ζ ⟨x, v₁ none⟩ = ζ ⟨x, C.left none⟩ := by rw [h5 none (Option.some_ne_none a).symm]
    have h15 : ∏ a' ∈ Finset.univ.erase a, ε ⟨C.letter a', v₁ (some a')⟩ =
        ∏ a' ∈ Finset.univ.erase a, ε ⟨C.letter a', C.left (some a')⟩ :=
      Finset.prod_congr rfl fun a' ha' => by
        rw [h5 _ fun h => Finset.ne_of_mem_erase ha' (Option.some_injective _ h)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)] at h8
    change (s₁ : ℤ) = (ζ ⟨x, v₁ none⟩ * ∏ a', ε ⟨C.letter a', v₁ (some a')⟩ : ℤˣ) at h9
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), h14, h15, h4] at h9
    rw [h8, h9, ← Units.val_mul, ← Units.val_mul]
    exact congrArg Units.val ((by decide : ∀ p q r s : ℤˣ, p * q = r * (p * s) * (r * (q * s)))
      _ _ _ _)
  refine ⟨fun c => if P c then ε c else if δ c.1 c.2 = 1 then 1 else -1, ζ, fun x v w hw hc => ?_,
    fun x C hC s hs => ?_, fun k hk z z' hz => ?_⟩
  · obtain ⟨C, -, hC⟩ := exists_word (τ := fun d => τ d) (fun d x s => congrFun (hτ d x) s) hw
    have h4 : ∀ i, ∀ c ∈ w i, P c := fun i c h4 => by
      have h5 : ∀ a : Σ i, Fin (C.length i), Q ⟨C.letter a, C.left (some a)⟩ := fun a =>
        hc a.1 _ (hC ▸ List.mem_ofFn.2 ⟨a.2, rfl⟩)
      obtain ⟨j, hj⟩ := List.mem_ofFn.1 ((congrFun hC i).symm ▸ h4)
      exact ⟨x, C, ⟨i, j⟩, h5, hj⟩
    rw [Finset.prod_congr rfl fun i _ => congrArg List.prod
      (List.map_congr_left fun c hc => if_pos (h4 i c hc))]
    exact h0 x v w hw hc
  · rw [h2 x C hC s hs, Finset.prod_congr rfl fun a _ => if_pos ⟨x, C, a, hC, rfl⟩]
  · by_cases h : P ⟨k, z⟩
    · obtain ⟨h', h4⟩ := h3 k hk z z' hz h
      simp only [if_pos h, if_pos h', h4]
    · have h4 : ∀ z, ((if δ k z = 1 then 1 else -1 : ℤˣ) : ℤ) = δ k z := fun z => by
        rcases (hJ k hk).eq_one_or z with h4 | h4 <;> rw [h4] <;> rfl
      simp only [if_neg h, if_neg fun h' => h (h3 k hk z' z hz.symm h').1, h4]

end SolvedChain

end FurtherProofs.PropertyP
