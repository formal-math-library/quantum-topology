/-
Planar tangles in a strip: images, straight lines and stacks.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.JoinTangle
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.PlanarDiagrams

/-!
# Planar tangles

A planar tangle of a matching in a strip is a finite disjoint union of compact connected pieces, one
for every arc of the matching and one for every circle.

## Main results

* `FurtherTheorems.GraphLikeBasis.isPlanarTangle_of_pieces`: tangles from their components.
* `FurtherTheorems.GraphLikeBasis.tangle_image`: images of tangles.
* `FurtherTheorems.GraphLikeBasis.tangle_stack`: tangles on top of each other.
-/

noncomputable section

open Set Function Sum
open Canon (PlanarMatching)
open Canon.PlanarMatching (loopCount outer stackSetoid)
open Canon.Skein (IsPlanarTangle stripEnd)
open TemperleyLiebB (Diagram Compat)

namespace FurtherTheorems.GraphLikeBasis

variable {m n k c : ℕ}

/-- The outer ends on one piece of a stack are the two ends of an arc of the stacked matching. -/
theorem stack_rel_iff (D : PlanarMatching m n) (E : PlanarMatching n k) (z w : Fin m ⊕ Fin k) :
    (stackSetoid D E).r (outer z) (outer w) ↔ w = z ∨ w = (D.comp E).partner z := by
  classical
  obtain ⟨a, rfl⟩ := Diagram.toMatching.surjective D
  obtain ⟨b, rfl⟩ := Diagram.toMatching.surjective E
  rw [← Diagram.toMatching_comp, Diagram.toMatching_partner]
  set s := stackSetoid (Diagram.toMatching a) (Diagram.toMatching b)
  -- the colourings of the outer ends that extend to the pieces of the stack
  have key : ∀ f : Fin m ⊕ Fin k → Bool, Compat (a.comp b).1 f ↔
      ∃ g : Fin m ⊕ (Fin n ⊕ Fin k) → Bool, g ∘ outer = f ∧ ∀ u v, s.r u v → g u = g v := by
    intro f
    have h := Diagram.card_compat a b (f ∘ inl) (f ∘ inr)
    rw [Sum.elim_comp_inl_inr, Fintype.card_bool] at h
    constructor
    · intro hf
      rw [if_pos hf, mul_one] at h
      obtain ⟨β, hβ⟩ := Finset.card_pos.1 (h ▸ pow_pos two_pos _)
      exact ⟨_, funext fun u => by cases u <;> rfl,
        (Diagram.compat_iff_invariant a b _ β _).1 (Finset.mem_filter.1 hβ).2⟩
    · rintro ⟨g, rfl, hg⟩
      by_contra hf
      rw [if_neg hf, mul_zero, Finset.card_eq_zero] at h
      refine Finset.eq_empty_iff_forall_notMem.1 h (fun j => g (inr (inl j)))
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Diagram.compat_iff_invariant a b _ _ _).2 ?_⟩)
      have e : Sum.elim ((g ∘ outer) ∘ inl) (Sum.elim (fun j => g (inr (inl j)))
          ((g ∘ outer) ∘ inr)) = g := funext fun u => by rcases u with u | u | u <;> rfl
      rwa [e]
  constructor
  · intro h
    have hi : Involutive (a.comp b).1 := (a.comp b).2.1
    obtain ⟨g, hg, hgs⟩ := (key fun u => decide (u = z ∨ u = (a.comp b).1 z)).1 fun u =>
      decide_eq_decide.2 (by rw [hi.eq_iff, hi.injective.eq_iff, or_comm])
    have h1 := hgs _ _ h
    rw [← comp_apply (f := g), hg, ← comp_apply (f := g), hg] at h1
    exact of_decide_eq_true (h1.symm.trans (decide_eq_true (.inl rfl)))
  · rintro (rfl | rfl)
    · exact s.refl _
    · have h := (key fun u => decide (s.r (outer z) (outer u))).2
        ⟨fun v => decide (s.r (outer z) v), rfl, fun u v h => decide_eq_decide.2
          ⟨fun h' => s.trans h' h, fun h' => s.trans h' (s.symm h)⟩⟩ z
      exact of_decide_eq_true (h.trans (decide_eq_true (s.refl _)))

section

variable {x : Fin m → ℝ} {y : Fin n → ℝ} {a b : ℝ} {T : Set (ℝ × ℝ)} {D : PlanarMatching m n}

/-- **Tangles from their components.**  Finitely many disjoint compact connected sets in a strip are
a tangle when they meet its sides in the ends, the two ends of each arc on one of the sets. -/
theorem isPlanarTangle_of_pieces {ι : Type*} [Finite ι] {P : ι → Set (ℝ × ℝ)}
    (hP : ∀ i, IsCompact (P i) ∧ IsConnected (P i)) (hd : ∀ i j p, p ∈ P i → p ∈ P j → i = j)
    (hs : ∀ i, ∀ p ∈ P i, p.2 ∈ Icc a b ∧ (p.2 = a ∨ p.2 = b → p ∈ range (stripEnd x y a b)))
    {e : Fin m ⊕ Fin n → ι} (he : ∀ z w, e z = e w ↔ w = z ∨ w = D.partner z)
    (hend : ∀ z, stripEnd x y a b z ∈ P (e z)) (hc : Nat.card ↥(range e)ᶜ = c) :
    IsPlanarTangle x y a b (⋃ i, P i) D c := by
  let σ := (Finite.equivFinOfCardEq hc).symm
  have hdis : ∀ {i j}, i ≠ j → Disjoint (P i) (P j) := fun h =>
    disjoint_left.2 fun p hi hj => h (hd _ _ p hi hj)
  refine ⟨fun z => P (e z), fun i => P (σ i), ?_, fun z => ⟨(hP _).1, (hP _).2, hend z,
    congrArg P ((he _ _).2 (.inr (D.partner_involutive z).symm)), fun p hp => ⟨(hs _ p hp).1,
      fun h => ?_⟩⟩, fun i => ⟨(hP _).1, (hP _).2, fun p hp => ?_⟩,
    fun z w h h' => hdis fun h'' => ((he z w).1 h'').elim h h',
    fun z i => hdis fun h => (σ i).2 ⟨z, h⟩,
    fun i j h => hdis fun h' => h (σ.injective (Subtype.ext h'))⟩
  · refine subset_antisymm (iUnion_subset fun i => ?_)
      (union_subset (iUnion_subset fun z => subset_iUnion P _)
        (iUnion_subset fun i => subset_iUnion P _))
    by_cases h : i ∈ range e
    · obtain ⟨z, rfl⟩ := h
      exact (subset_iUnion (fun z => P (e z)) z).trans subset_union_left
    · have := subset_iUnion (fun j => P (σ j)) (σ.symm ⟨i, h⟩)
      rw [σ.apply_symm_apply] at this
      exact this.trans subset_union_right
  · obtain ⟨w, rfl⟩ := (hs _ p hp).2 h
    exact ((he z w).1 (hd _ _ _ hp (hend w))).imp (congrArg _) (congrArg _)
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hs _ p hp
    have h4 : ¬ (p.2 = a ∨ p.2 = b) := fun h => by
      obtain ⟨w, rfl⟩ := h3 h
      exact (σ i).2 ⟨w, hd _ _ _ (hend w) hp⟩
    exact ⟨h1.lt_of_ne fun h => h4 (.inl h.symm), h2.lt_of_ne fun h => h4 (.inr h)⟩

/-- The components of a tangle, for the arcs and for the circles. -/
theorem exists_tangle_pieces (h : IsPlanarTangle x y a b T D c) :
    ∃ P : (Fin m ⊕ Fin n) ⊕ Fin c → Set (ℝ × ℝ), T = ⋃ u, P u ∧
      (∀ u, IsCompact (P u) ∧ IsConnected (P u)) ∧
      (∀ u v p, p ∈ P u → p ∈ P v → u = v ∨ ∃ z, u = inl z ∧ v = inl (D.partner z)) ∧
      (∀ p ∈ T, p.2 ∈ Icc a b ∧ (p.2 = a ∨ p.2 = b → p ∈ range (stripEnd x y a b))) ∧
      ∀ z, stripEnd x y a b z ∈ P (inl z) ∧ P (inl (D.partner z)) = P (inl z) := by
  obtain ⟨K, O, rfl, hK, hO, hKK, hKO, hOO⟩ := h.exists_pieces
  refine ⟨Sum.elim K O, by simp [iUnion_sum], ?_, ?_, ?_, fun z => ⟨(hK z).2.2.1, (hK z).2.2.2.1⟩⟩
  · rintro (z | i)
    exacts [⟨(hK z).1, (hK z).2.1⟩, ⟨(hO i).1, (hO i).2.1⟩]
  · rintro (z | i) (w | j) p hp hp'
    · by_contra! h
      exact disjoint_left.1 (hKK z w (fun e => h.1 (congrArg inl e.symm))
        fun e => h.2 z rfl (congrArg inl e)) hp hp'
    · exact (disjoint_left.1 (hKO z j) hp hp').elim
    · exact (disjoint_left.1 (hKO w i) hp' hp).elim
    · by_contra! h
      exact disjoint_left.1 (hOO fun e => h.1 (congrArg inr e)) hp hp'
  · rintro p (hp | hp)
    · obtain ⟨z, hz⟩ := mem_iUnion.1 hp
      obtain ⟨h1, h2⟩ := (hK z).2.2.2.2 p hz
      exact ⟨h1, fun h => (h2 h).elim (fun e => ⟨_, e.symm⟩) fun e => ⟨_, e.symm⟩⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      have h := (hO i).2.2 p hi
      exact ⟨Ioo_subset_Icc_self h, fun e => e.elim (fun e => (h.1.ne' e).elim)
        fun e => (h.2.ne e).elim⟩

/-- A tangle lies between the levels of its strip. -/
theorem tangle_level_mem (h : IsPlanarTangle x y a b T D c) {p : ℝ × ℝ} (hp : p ∈ T) :
    p.2 ∈ Icc a b := by
  obtain ⟨_, -, -, -, hs, -⟩ := exists_tangle_pieces h
  exact (hs p hp).1

/-- A map which is continuous and injective on a tangle, and which takes its ends to ends and no
other point to the sides of a strip, takes it to a tangle. -/
theorem tangle_imageOn {x' : Fin m → ℝ} {y' : Fin n → ℝ} {a' b' : ℝ}
    (h : IsPlanarTangle x y a b T D c) {f : ℝ × ℝ → ℝ × ℝ} (hf : ContinuousOn f T)
    (hinj : InjOn f T) (hend : ∀ z, f (stripEnd x y a b z) = stripEnd x' y' a' b' z)
    (hs : ∀ p ∈ T, (f p).2 ∈ Icc a' b' ∧ ((f p).2 = a' ∨ (f p).2 = b' → p.2 = a ∨ p.2 = b)) :
    IsPlanarTangle x' y' a' b' (f '' T) D c := by
  obtain ⟨K, O, rfl, hK, hO, hKK, hKO, hOO⟩ := h.exists_pieces
  have hKs := fun z => (subset_iUnion K z).trans (subset_union_left (t := ⋃ i, O i))
  have hOs := fun i => (subset_iUnion O i).trans (subset_union_right (s := ⋃ z, K z))
  refine ⟨fun z => f '' K z, fun i => f '' O i, by simp only [image_union, image_iUnion],
    fun z => ⟨(hK z).1.image_of_continuousOn (hf.mono (hKs z)),
      (hK z).2.1.image f (hf.mono (hKs z)), ⟨_, (hK z).2.2.1, hend z⟩,
      congrArg (image f) (hK z).2.2.2.1, ?_⟩,
    fun i => ⟨(hO i).1.image_of_continuousOn (hf.mono (hOs i)),
      (hO i).2.1.image f (hf.mono (hOs i)), ?_⟩,
    fun z w h h' => (hKK z w h h').image hinj (hKs z) (hKs w),
    fun z i => (hKO z i).image hinj (hKs z) (hOs i),
    fun i j h => (hOO h).image hinj (hOs i) (hOs j)⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h1, h2⟩ := hs p (hKs z hp)
    rw [← hend, ← hend]
    exact ⟨h1, fun h => (((hK z).2.2.2.2 p hp).2 (h2 h)).imp (congrArg f) (congrArg f)⟩
  · rintro _ ⟨p, hp, rfl⟩
    have h1 := (hO i).2.2 p hp
    obtain ⟨h2, h3⟩ := hs p (hOs i hp)
    have h4 : ¬ ((f p).2 = a' ∨ (f p).2 = b') := fun h => (h3 h).elim h1.1.ne' h1.2.ne
    exact ⟨h2.1.lt_of_ne fun h => h4 (.inl h.symm), h2.2.lt_of_ne fun h => h4 (.inr h)⟩

/-- A continuous injective map of the plane which takes the ends and the sides of a strip to those
of another takes tangles to tangles. -/
theorem tangle_image {x' : Fin m → ℝ} {y' : Fin n → ℝ} {a' b' : ℝ}
    (h : IsPlanarTangle x y a b T D c) {f : ℝ × ℝ → ℝ × ℝ} (hf : Continuous f) (hinj : Injective f)
    (hend : ∀ z, f (stripEnd x y a b z) = stripEnd x' y' a' b' z)
    (hs : ∀ p, p.2 ∈ Icc a b →
      (f p).2 ∈ Icc a' b' ∧ ((f p).2 = a' ∨ (f p).2 = b' → p.2 = a ∨ p.2 = b)) :
    IsPlanarTangle x' y' a' b' (f '' T) D c :=
  tangle_imageOn h hf.continuousOn hinj.injOn hend fun p hp => hs p (tangle_level_mem h hp)

/-- Tangles at other levels. -/
theorem tangle_levels (h : IsPlanarTangle x y a b T D c) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hm : StrictMono ψ) : IsPlanarTangle x y (ψ a) (ψ b) ((fun p => (p.1, ψ p.2)) '' T) D c :=
  tangle_image h (by fun_prop)
    (fun _ _ e => Prod.ext (Prod.ext_iff.1 e).1 (hm.injective (Prod.ext_iff.1 e).2))
    (by rintro (r | r) <;> rfl) fun _ hp => ⟨⟨hm.monotone hp.1, hm.monotone hp.2⟩,
      fun e => e.imp (fun e => hm.injective e) fun e => hm.injective e⟩

/-- Vertical segments are a tangle of the straight strands. -/
theorem isPlanarTangle_segments (hx : Injective x) (hab : a < b) :
    IsPlanarTangle x x a b {p | p.2 ∈ Icc a b ∧ ∃ i, p.1 = x i} (PlanarMatching.id m) 0 := by
  have e : {p : ℝ × ℝ | p.2 ∈ Icc a b ∧ ∃ i, p.1 = x i} = ⋃ i, {x i} ×ˢ Icc a b := by
    ext p
    simp [and_comm]
  rw [e]
  refine isPlanarTangle_of_pieces (e := Sum.elim id id)
    (fun i => ⟨isCompact_singleton.prod isCompact_Icc,
      isConnected_singleton.prod (isConnected_Icc hab.le)⟩)
    (fun i j p h h' => hx (h.1.symm.trans h'.1)) ?_ ?_ ?_ ?_
  · rintro i ⟨_, v⟩ ⟨rfl, hv⟩
    exact ⟨hv, fun h => h.elim (fun h => ⟨inl i, Prod.ext rfl h.symm⟩)
      fun h => ⟨inr i, Prod.ext rfl h.symm⟩⟩
  · rintro (z | z) (w | w) <;> simp [PlanarMatching.id, eq_comm]
  · rintro (z | z)
    exacts [⟨rfl, left_mem_Icc.2 hab.le⟩, ⟨rfl, right_mem_Icc.2 hab.le⟩]
  · exact Nat.card_eq_zero.2 (.inl ⟨fun i => i.2 ⟨inl i.1, rfl⟩⟩)

end

/-- **Tangles on top of each other** are a tangle of the stacked matching. -/
theorem tangle_stack {x : Fin m → ℝ} {y : Fin n → ℝ} {z : Fin k → ℝ} {a b e : ℝ}
    {D : PlanarMatching m n} {E : PlanarMatching n k} {T T' : Set (ℝ × ℝ)} {c c' : ℕ}
    (hab : a < b) (hbe : b < e) (hy : Injective y) (h : IsPlanarTangle x y a b T D c)
    (h' : IsPlanarTangle y z b e T' E c') :
    IsPlanarTangle x z a e (T ∪ T') (D.comp E) (c + c' + loopCount D E) := by
  obtain ⟨P, rfl, hP, hPP, hPs, hPe⟩ := exists_tangle_pieces h
  obtain ⟨Q, rfl, hQ, hQQ, hQs, hQe⟩ := exists_tangle_pieces h'
  set s := stackSetoid D E
  -- the piece of the stack in which a piece of one of the tangles lies
  let f : (Fin m ⊕ Fin n) ⊕ Fin c → Quotient s ⊕ (Fin c ⊕ Fin c') :=
    Sum.map (fun u => ⟦u.map id inl⟧) inl
  let g : (Fin n ⊕ Fin k) ⊕ Fin c' → Quotient s ⊕ (Fin c ⊕ Fin c') :=
    Sum.map (fun u => ⟦inr u⟧) inr
  have hf : ∀ u v p, p ∈ P u → p ∈ P v → f u = f v := fun u v p hu hv => by
    obtain rfl | ⟨z, rfl, rfl⟩ := hPP u v p hu hv
    · rfl
    · exact congrArg inl (Quotient.sound (.rel _ _ (.inl (by cases z <;> rfl))))
  have hg : ∀ u v p, p ∈ Q u → p ∈ Q v → g u = g v := fun u v p hu hv => by
    obtain rfl | ⟨z, rfl, rfl⟩ := hQQ u v p hu hv
    · rfl
    · exact congrArg inl (Quotient.sound (.rel _ _ (.inr rfl)))
  have hfg : ∀ u v p, p ∈ P u → p ∈ Q v → f u = g v := fun u v p hu hv => by
    obtain ⟨h1, h2⟩ := hPs p (mem_iUnion.2 ⟨u, hu⟩)
    obtain ⟨h3, h4⟩ := hQs p (mem_iUnion.2 ⟨v, hv⟩)
    have hb := le_antisymm h1.2 h3.1
    obtain ⟨i | i, rfl⟩ := h2 (.inr hb)
    · exact absurd hb hab.ne
    obtain ⟨j | j, hj⟩ := h4 (.inl hb)
    · obtain rfl := hy (congrArg Prod.fst hj)
      exact (hf _ _ _ hu (hPe _).1).trans (hg _ _ _ (hQe (inl j)).1 hv)
    · exact absurd (congrArg Prod.snd hj) hbe.ne'
  let R : Quotient s ⊕ (Fin c ⊕ Fin c') → Set (ℝ × ℝ) := fun i =>
    (⋃ u ∈ f ⁻¹' {i}, P u) ∪ ⋃ u ∈ g ⁻¹' {i}, Q u
  have hR : ∀ {i p}, p ∈ R i ↔ (∃ u, f u = i ∧ p ∈ P u) ∨ ∃ u, g u = i ∧ p ∈ Q u := fun {i p} => by
    simp only [R, mem_union, mem_iUnion, exists_prop, mem_preimage, mem_singleton_iff]
  have hPR : ∀ u, P u ⊆ R (f u) := fun u p hp => hR.2 (.inl ⟨u, rfl, hp⟩)
  have hQR : ∀ u, Q u ⊆ R (g u) := fun u p hp => hR.2 (.inr ⟨u, rfl, hp⟩)
  have e₀ : (⋃ u, P u) ∪ ⋃ u, Q u = ⋃ i, R i := by
    refine subset_antisymm (union_subset (iUnion_subset fun u => (hPR u).trans (subset_iUnion R _))
      (iUnion_subset fun u => (hQR u).trans (subset_iUnion R _))) (iUnion_subset fun i p hp => ?_)
    exact (hR.1 hp).imp (fun ⟨u, _, h⟩ => mem_iUnion.2 ⟨u, h⟩) fun ⟨u, _, h⟩ => mem_iUnion.2 ⟨u, h⟩
  -- the points of the three levels, and the pieces through them
  let pt : Fin m ⊕ (Fin n ⊕ Fin k) → ℝ × ℝ := Sum.elim (fun i => (x i, a)) (stripEnd y z b e)
  have hpt : ∀ u, stripEnd x y a b u = pt (u.map id inl) := by rintro (u | u) <;> rfl
  have hmem : ∀ u, pt u ∈ R (inl ⟦u⟧) := by
    rintro (u | u)
    exacts [hPR (inl (inl u)) (hPe (inl u)).1, hQR (inl u) (hQe u).1]
  have hrefl : ∀ u, ∃ t ⊆ R (inl ⟦u⟧), IsPreconnected t ∧ pt u ∈ t ∧ pt u ∈ t := fun u =>
    ⟨{pt u}, singleton_subset_iff.2 (hmem u), isPreconnected_singleton, rfl, rfl⟩
  have hlow : ∀ w : Fin m ⊕ Fin n, ∃ t ⊆ R (inl ⟦w.map id inl⟧), IsPreconnected t ∧
      pt (w.map id inl) ∈ t ∧ pt ((D.partner w).map id inl) ∈ t := fun w =>
    ⟨P (inl w), hPR (inl w), (hP _).2.isPreconnected, by rw [← hpt]; exact (hPe w).1,
      by rw [← hpt, ← (hPe w).2]; exact (hPe _).1⟩
  have hchain : ∀ u v, s.r u v → ∃ t ⊆ R (inl ⟦u⟧), IsPreconnected t ∧ pt u ∈ t ∧ pt v ∈ t := by
    intro u v huv
    induction huv with
    | rel u v h =>
      rcases h with rfl | rfl
      · rcases u with u | u | u
        exacts [hlow (inl u), hlow (inr u), hrefl _]
      · rcases u with u | u
        exacts [hrefl _, ⟨Q (inl u), hQR (inl u), (hQ _).2.isPreconnected, (hQe u).1,
          by rw [← (hQe u).2]; exact (hQe _).1⟩]
    | refl u => exact hrefl u
    | symm u v h ih =>
      obtain ⟨t, ht, h1, h2, h3⟩ := ih
      exact ⟨t, Quotient.sound (s := s) h ▸ ht, h1, h3, h2⟩
    | trans u v w h₁ h₂ ih₁ ih₂ =>
      obtain ⟨t₁, ht₁, h1, h2, h3⟩ := ih₁
      obtain ⟨t₂, ht₂, h4, h5, h6⟩ := ih₂
      exact ⟨t₁ ∪ t₂, union_subset ht₁ (Quotient.sound (s := s) h₁ ▸ ht₂), h1.union _ h3 h5 h4,
        .inl h2, .inr h6⟩
  rw [e₀]
  refine isPlanarTangle_of_pieces (e := fun o => inl ⟦outer o⟧) (fun i => ⟨?_, ?_⟩)
    (fun i j p hi hj => ?_) (fun i p hp => ?_)
    (fun o o' => (inl_injective.eq_iff.trans Quotient.eq).trans (stack_rel_iff D E o o')) ?_ ?_
  · exact ((toFinite _).isCompact_biUnion fun u _ => (hP u).1).union
      ((toFinite _).isCompact_biUnion fun u _ => (hQ u).1)
  · rcases i with q | i | i
    · obtain ⟨u, rfl⟩ := q.exists_rep
      refine ⟨⟨pt u, hmem u⟩, isPreconnected_of_forall (pt u) fun p hp => ?_⟩
      obtain ⟨v, hv, t, ht, h1, h2, h3⟩ : ∃ v, s.r u v ∧ ∃ t ⊆ R (inl ⟦u⟧),
          IsPreconnected t ∧ pt v ∈ t ∧ p ∈ t := by
        obtain ⟨w | w, hw, hp⟩ | ⟨w | w, hw, hp⟩ := hR.1 hp
        · exact ⟨_, Quotient.exact (inl_injective hw).symm, P (inl w), hw ▸ hPR (inl w),
            (hP _).2.isPreconnected, by rw [← hpt]; exact (hPe w).1, hp⟩
        · simp [f] at hw
        · exact ⟨_, Quotient.exact (inl_injective hw).symm, Q (inl w), hw ▸ hQR (inl w),
            (hQ _).2.isPreconnected, (hQe w).1, hp⟩
        · simp [g] at hw
      obtain ⟨t', ht', h4, h5, h6⟩ := hchain u v hv
      exact ⟨t' ∪ t, union_subset ht' ht, .inl h5, .inr h3, h4.union _ h6 h2 h1⟩
    · have : R (inr (inl i)) = P (inr i) := by
        refine subset_antisymm (fun p hp => ?_) (hPR (inr i))
        obtain ⟨w | w, hw, hp⟩ | ⟨w | w, hw, hp⟩ := hR.1 hp <;> simp [f, g] at hw
        exact hw ▸ hp
      exact this ▸ (hP _).2
    · have : R (inr (inr i)) = Q (inr i) := by
        refine subset_antisymm (fun p hp => ?_) (hQR (inr i))
        obtain ⟨w | w, hw, hp⟩ | ⟨w | w, hw, hp⟩ := hR.1 hp <;> simp [f, g] at hw
        exact hw ▸ hp
      exact this ▸ (hQ _).2
  · obtain ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩ := hR.1 hi <;> obtain ⟨v, rfl, hv⟩ | ⟨v, rfl, hv⟩ := hR.1 hj
    exacts [hf _ _ _ hu hv, hfg _ _ _ hu hv, (hfg _ _ _ hv hu).symm, hg _ _ _ hu hv]
  · obtain hp | hp := (e₀.symm ▸ mem_iUnion.2 ⟨i, hp⟩ : p ∈ (⋃ u, P u) ∪ ⋃ u, Q u)
    · obtain ⟨h1, h2⟩ := hPs p hp
      refine ⟨⟨h1.1, h1.2.trans hbe.le⟩, fun h => ?_⟩
      obtain ⟨u | u, rfl⟩ := h2 (h.imp_right fun h => ((h1.2.trans_lt hbe).ne h).elim)
      · exact ⟨inl u, rfl⟩
      · exact (h.elim hab.ne' hbe.ne).elim
    · obtain ⟨h1, h2⟩ := hQs p hp
      refine ⟨⟨hab.le.trans h1.1, h1.2⟩, fun h => ?_⟩
      obtain ⟨u | u, rfl⟩ := h2 (h.imp_left fun h => ((hab.trans_le h1.1).ne' h).elim)
      · exact (h.elim hab.ne' hbe.ne).elim
      · exact ⟨inr u, rfl⟩
  · rintro (o | o)
    exacts [hPR (inl (inl o)) (hPe (inl o)).1, hQR (inl (inr o)) (hQe (inr o)).1]
  · have hl : loopCount D E = Nat.card {q : Quotient s // ∀ o, ⟦outer o⟧ ≠ q} := rfl
    rw [hl, Nat.card_congr (Equiv.subtypeSum.trans (Equiv.sumCongr
      (Equiv.subtypeEquivRight fun q => (by simp : _ ↔ ∀ o, ⟦outer o⟧ ≠ q))
      (Equiv.subtypeUnivEquiv fun i => by simp))), Nat.card_sum]
    simp [add_comm]

end FurtherTheorems.GraphLikeBasis

end
