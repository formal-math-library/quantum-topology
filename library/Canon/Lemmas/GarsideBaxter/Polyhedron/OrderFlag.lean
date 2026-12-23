import Canon.Lemmas.GarsideBaxter.Polyhedron.Contiguity
import Canon.Lemmas.GarsideBaxter.Polyhedron.Flag

/-!
# Flag complexes of intervals in an ordered group

Let a submonoid `P` of a group define a left invariant partial order with meets, let `δ` be
positive and normalise `P`, and let every element be carried into `P` by a power of `δ`. A finite
set of vertices lies between some `a` and `a δ ^ n`; the maps `v ↦ v ⊓ a δ ^ j`, for `j` from `n`
down to `0`, join the identity to the constant map `a` through contiguous maps. So the flag
complex of the elements between `1` and `δ` is finitely null.

* `GarsideBaxter.Polyhedron.isFinitelyNull_flag_of_glb`: the statement, for meets.
* `GarsideBaxter.Polyhedron.isFinitelyNull_flag_of_lub`: the statement, for joins.
-/

namespace GarsideBaxter.Polyhedron

variable {G : Type*} [Group G] {P : Submonoid G} {δ : G}

/-- An element that normalises `P` does so with its powers. -/
theorem pow_conj_mem_iff (hconj : ∀ g, δ⁻¹ * g * δ ∈ P ↔ g ∈ P) (n : ℕ) (x : G) :
    (δ ^ n)⁻¹ * x * δ ^ n ∈ P ↔ x ∈ P := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [← ih x, ← hconj ((δ ^ n)⁻¹ * x * δ ^ n)]
    simp [pow_succ, mul_assoc]

/-- With meets, the flag complex of the elements between `1` and `δ` is finitely null. -/
theorem isFinitelyNull_flag_of_glb (hδ : δ ∈ P) (hanti : ∀ g ∈ P, g⁻¹ ∈ P → g = 1)
    (hconj : ∀ g, δ⁻¹ * g * δ ∈ P ↔ g ∈ P) (hpow : ∀ g, ∃ k : ℕ, δ ^ k * g ∈ P)
    (hglb : ∀ g h, ∃ d, d⁻¹ * g ∈ P ∧ d⁻¹ * h ∈ P ∧
      ∀ e, e⁻¹ * g ∈ P → e⁻¹ * h ∈ P → e⁻¹ * d ∈ P) :
    IsFinitelyNull (flag {x | x ∈ P ∧ x⁻¹ * δ ∈ P}) := by
  classical
  set I := {x | x ∈ P ∧ x⁻¹ * δ ∈ P}
  let _ : PartialOrder G :=
    { le := fun g h => g⁻¹ * h ∈ P
      le_refl := fun g => by simp [one_mem]
      le_trans := fun g h k h₁ h₂ => by simpa [mul_assoc] using mul_mem h₁ h₂
      le_antisymm := fun g h h₁ h₂ => inv_mul_eq_one.1 (hanti _ h₁ (by simpa using h₂)) }
  have le_def : ∀ {g h : G}, g ≤ h ↔ g⁻¹ * h ∈ P := Iff.rfl
  have mul_delta : ∀ {g h : G}, g * δ ≤ h * δ ↔ g ≤ h := fun {g h} => by
    rw [le_def, le_def, ← hconj (g⁻¹ * h)]
    simp [mul_assoc]
  have simple_iff : ∀ {g h : G}, g⁻¹ * h ∈ I ↔ g ≤ h ∧ h ≤ g * δ := fun {g h} => by
    simp only [le_def, I, Set.mem_ofPred_eq, mul_inv_rev, inv_inv, mul_assoc]
  have h1 : (1 : G) ∈ I := ⟨one_mem _, by simpa using hδ⟩
  have exists_between : ∀ g, ∃ k : ℕ, ∀ l, k ≤ l → δ ^ l * g ∈ P ∧ g⁻¹ * δ ^ l ∈ P := by
    have up : ∀ g, ∃ k : ℕ, ∀ l, k ≤ l → δ ^ l * g ∈ P := fun g => by
      obtain ⟨k, hk⟩ := hpow g
      refine ⟨k, fun l hl => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hl
      rw [pow_add, mul_assoc]
      exact mul_mem (pow_mem hδ j) hk
    intro g
    obtain ⟨k, hk⟩ := up g
    obtain ⟨k', hk'⟩ := up g⁻¹
    refine ⟨k + k', fun l hl => ⟨hk l (by omega), ?_⟩⟩
    simpa [mul_assoc] using (pow_conj_mem_iff hconj l _).2 (hk' l (by omega))
  refine isFinitelyNull_of_contiguous ⟨_, singleton_mem_flag h1 1⟩ fun L hLf hL => ?_
  let s := hLf.toFinset.biUnion id
  have hs : ∀ σ ∈ L.faces, σ ⊆ s := fun σ hσ =>
    Finset.subset_biUnion_of_mem id (hLf.mem_toFinset.2 hσ)
  choose k hk using exists_between
  set n := s.sup k
  set a := (δ ^ n)⁻¹
  have hbot : ∀ v ∈ s, a ≤ v := fun v hv => le_def.2 (by
    simpa [a] using (hk v n (Finset.le_sup hv)).1)
  have htop : ∀ v ∈ s, v ≤ a * δ ^ (n + n) := fun v hv => le_def.2 (by
    simpa [a, pow_add] using (hk v n (Finset.le_sup hv)).2)
  choose meet hmeetl hmeetr hmeet using hglb
  let f : ℕ → G → G := fun j v => meet v (a * δ ^ j)
  have hmono : ∀ i j, i ≤ j → a * δ ^ i ≤ a * δ ^ j := fun i j hij => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [le_def, pow_add]
    simpa [mul_assoc] using pow_mem (hδ) d
  have hf : ∀ j, Monotone (f j) := fun j v w hvw =>
    le_def.2 (hmeet _ _ _ (le_trans (hmeetl v _) hvw) (hmeetr v _))
  have hff : ∀ j v, f j v ≤ f (j + 1) v := fun j v =>
    le_def.2 (hmeet _ _ _ (hmeetl v _) (le_trans (hmeetr v _) (hmono j _ (Nat.le_succ j))))
  have hchain : ∀ σ ∈ L.faces, IsChain (· ≤ ·) (σ : Set G) := fun σ hσ x hx y hy _ =>
    ((hL hσ).2 x hx y hy).imp (fun h => (simple_iff.1 h).1) fun h => (simple_iff.1 h).1
  -- on a face, the values of two neighbouring maps span at most one fundamental element
  have step : ∀ j, Relation.ReflTransGen (IsContiguous L (flag (I))) (f (j + 1))
      (f j) := fun j => by
    have := contiguous_of_monotone (K := flag (I)) s hs hchain
      ((hf j).monotoneOn _) ((hf (j + 1)).monotoneOn _) (fun v _ => hff j v) ?_
    · have : Std.Symm (IsContiguous L (flag (I))) := ⟨fun _ _ => IsContiguous.symm⟩
      exact symm_of _ ‹Relation.ReflTransGen _ (f j) (f (j + 1))›
    intro σ hσ ρ hne hρ hρc
    have span : ∀ x ∈ σ, ∀ y ∈ σ, y ≤ x * δ := fun x hx y hy => by
      rcases (hL hσ).2 x hx y hy with h | h
      · exact (simple_iff.1 h).2
      · refine (simple_iff.1 h).1.trans (le_def.2 ?_)
        rw [inv_mul_cancel_left]
        exact hδ
    have bound : ∀ x ∈ σ, ∀ y ∈ σ, f (j + 1) y ≤ f j x * δ := fun x hx y hy => by
      obtain ⟨c, hc⟩ : ∃ c, c * δ = f (j + 1) y :=
        ⟨f (j + 1) y * δ⁻¹, inv_mul_cancel_right _ _⟩
      rw [← hc, mul_delta]
      refine le_def.2 (hmeet _ _ _ (le_def.1 (mul_delta.1 ?_)) (le_def.1 (mul_delta.1 ?_)))
      · rw [hc]
        exact le_trans (le_def.2 (hmeetl y _)) (span x hx y hy)
      · rw [hc, mul_assoc, ← pow_succ]
        exact le_def.2 (hmeetr y _)
    refine ⟨hne, fun u hu v hv => ?_⟩
    have key : ∀ u ∈ ρ, ∀ v ∈ ρ, u ≤ v → u⁻¹ * v ∈ I := fun u hu v hv huv => by
      refine simple_iff.2 ⟨huv, ?_⟩
      have lower : ∀ u ∈ ρ, ∃ x ∈ σ, f j x ≤ u := fun u hu => by
        rcases Finset.mem_union.1 (hρ hu) with h | h <;>
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
        exacts [⟨x, hx, le_rfl⟩, ⟨x, hx, hff j x⟩]
      have upper : ∃ y ∈ σ, v ≤ f (j + 1) y := by
        rcases Finset.mem_union.1 (hρ hv) with h | h <;>
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
        exacts [⟨x, hx, hff j x⟩, ⟨x, hx, le_rfl⟩]
      obtain ⟨x, hx, hxu⟩ := lower u hu
      obtain ⟨y, hy, hvy⟩ := upper
      exact hvy.trans ((bound x hx y hy).trans (mul_delta.2 hxu))
    rcases eq_or_ne u v with rfl | hne'
    · exact .inl (by rw [inv_mul_cancel]; exact h1)
    · exact (hρc hu hv hne').imp (key u hu v hv) (key v hv u hu)
  have hid : ∀ v ∈ s, f (n + n) v = v := fun v hv => le_antisymm (le_def.2 (hmeetl _ _))
    (le_def.2 (hmeet _ _ _ (le_def.1 le_rfl) (le_def.1 (htop v hv))))
  have hconst : ∀ v ∈ s, f 0 v = a := fun v hv =>
    le_antisymm ((le_def.2 (hmeetr v _)).trans (le_of_eq (by rw [pow_zero, mul_one])))
      (le_def.2 (hmeet _ _ _ (le_def.1 (hbot v hv)) (by simp [one_mem])))
  refine ⟨generated {{a}}, f 0, isFinitelyNull_of_cone a (mem_generated rfl
    (Finset.singleton_nonempty a)) fun σ ⟨_, τ, hτ, hστ⟩ => ⟨Finset.insert_nonempty _ _, τ, hτ,
      Finset.insert_subset (by simp [Set.mem_singleton_iff.1 hτ]) hστ⟩,
    generated_le (Set.singleton_subset_iff.2 (singleton_mem_flag h1 a)), fun σ hσ => ?_, ?_⟩
  · refine ⟨(L.isRelLowerSet_faces hσ).1.image _, {a}, rfl, fun x hx => ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    simp [hconst v (hs σ hσ hv)]
  · refine (Relation.ReflTransGen.single (b := f (n + n)) fun σ hσ => ?_).trans ?_
    · rw [Finset.image_congr fun v hv => hid v (hs σ hσ hv)]
      simpa using hL hσ
    · clear hid
      induction n + n with
      | zero => exact .refl
      | succ m ih => exact (step m).trans ih

/-- With joins, the flag complex of the elements between `1` and `δ` is finitely null. -/
theorem isFinitelyNull_flag_of_lub (hδ : δ ∈ P) (hanti : ∀ g ∈ P, g⁻¹ ∈ P → g = 1)
    (hconj : ∀ g, δ⁻¹ * g * δ ∈ P ↔ g ∈ P) (hpow : ∀ g, ∃ k : ℕ, δ ^ k * g ∈ P)
    (hlub : ∀ g h, ∃ d, g⁻¹ * d ∈ P ∧ h⁻¹ * d ∈ P ∧
      ∀ e, g⁻¹ * e ∈ P → h⁻¹ * e ∈ P → d⁻¹ * e ∈ P) :
    IsFinitelyNull (flag {x | x ∈ P ∧ x⁻¹ * δ ∈ P}) := by
  let Q : Submonoid G :=
    { carrier := {g | g⁻¹ ∈ P}
      one_mem' := by simp [one_mem]
      mul_mem' := fun {g h} hg hh => by simpa using mul_mem (s := P) hh hg }
  have conj' : ∀ g, δ * g * δ⁻¹ ∈ P ↔ g ∈ P := fun g => by
    rw [← hconj (δ * g * δ⁻¹)]
    simp [mul_assoc]
  have key := isFinitelyNull_flag_of_glb (P := Q) (δ := δ⁻¹) (by simpa [Q] using hδ)
    (fun g hg hg' => hanti g (by simpa [Q] using hg') hg)
    (fun g => by
      change (δ⁻¹⁻¹ * g * δ⁻¹)⁻¹ ∈ P ↔ g⁻¹ ∈ P
      rw [← conj' g⁻¹]
      simp [mul_assoc])
    (fun g => by
      obtain ⟨k, hk⟩ := hpow g⁻¹
      refine ⟨k, show ((δ⁻¹) ^ k * g)⁻¹ ∈ P from ?_⟩
      simpa [mul_assoc] using (pow_conj_mem_iff hconj k _).2 hk)
    (fun g h => by
      obtain ⟨d, hg, hh, hd⟩ := hlub g h
      exact ⟨d, by simpa [Q] using hg, by simpa [Q] using hh,
        fun e he he' => by simpa [Q] using hd e (by simpa [Q] using he) (by simpa [Q] using he')⟩)
  have e : ∀ x, x ∈ Q ∧ x⁻¹ * δ⁻¹ ∈ Q ↔ x⁻¹ ∈ P ∧ x⁻¹⁻¹ * δ ∈ P := fun x => by
    change x⁻¹ ∈ P ∧ (x⁻¹ * δ⁻¹)⁻¹ ∈ P ↔ _
    rw [← conj' (x⁻¹⁻¹ * δ)]
    simp [mul_assoc]
  convert key using 1
  refine SetLike.ext fun σ => and_congr_right fun _ => forall₂_congr fun a _ =>
    forall₂_congr fun b _ => ?_
  simp only [Set.mem_ofPred_eq, e, mul_inv_rev, inv_inv]
  exact or_comm

end GarsideBaxter.Polyhedron
