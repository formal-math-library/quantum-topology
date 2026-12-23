import Canon.Lemmas.Jacobi.GlueFuse

/-!
# Chains of glued edges as a relation, and gluing in two stages

The far end of a chain of glued edges is characterised without counting steps: two half-edges
are joined (`Jacobi.Diagram.Reach`) when a chain of edges and of glued legs leads from one to
the other, and for an involution of the legs the far end of the chain from a half-edge that is
not a glued leg is the only other such half-edge joined to it. This gives the comparison of a
gluing done at once with the same gluing done in two stages.
-/

namespace Jacobi

namespace Diagram

variable {V L : Type*}

/-- Two half-edges are joined by a chain that follows edges of the graph `D` and crosses legs
glued by `m`: the reflexive and transitive closure of the steps from a half-edge to the other
half of its edge and to its image under the map of the legs. -/
def Reach (D : Diagram V L) (m : L → L) : HalfEdge V L → HalfEdge V L → Prop :=
  Relation.ReflTransGen fun a b => b = D.pair a ∨ b = legMap m a

/-- Every half-edge is joined to itself. -/
theorem Reach.refl (D : Diagram V L) (m : L → L) (x : HalfEdge V L) : D.Reach m x x :=
  Relation.ReflTransGen.refl

/-- Chains can be put end to end. -/
theorem Reach.trans {D : Diagram V L} {m : L → L} {x y z : HalfEdge V L} (h : D.Reach m x y)
    (h' : D.Reach m y z) : D.Reach m x z :=
  Relation.ReflTransGen.trans h h'

/-- The two halves of an edge are joined. -/
theorem reach_pair (D : Diagram V L) (m : L → L) (x : HalfEdge V L) : D.Reach m x (D.pair x) :=
  Relation.ReflTransGen.single (Or.inl rfl)

/-- A leg is joined to the leg that it is glued to. -/
theorem reach_legMap (D : Diagram V L) (m : L → L) (x : HalfEdge V L) :
    D.Reach m x (legMap m x) :=
  Relation.ReflTransGen.single (Or.inr rfl)

/-- For an involution of the legs, being joined is a symmetric relation. -/
theorem Reach.symm {D : Diagram V L} {m : L → L} (hm : ∀ l, m (m l) = l) {x y : HalfEdge V L}
    (h : D.Reach m x y) : D.Reach m y x := by
  induction h with
  | refl => exact Reach.refl D m x
  | @tail b c _ hbc ih =>
    refine Reach.trans ?_ ih
    rcases hbc with rfl | rfl
    · have := reach_pair D m (D.pair b)
      rwa [D.pair_pair] at this
    · have := reach_legMap D m (legMap m b)
      rwa [legMap_legMap hm] at this

/-- Being joined along a map `m₂` of the legs implies being joined along `m`, when `m₂` moves
a leg only to where `m` moves it. -/
theorem Reach.mono {D : Diagram V L} {m m₂ : L → L} (hsub : ∀ l, m₂ l = l ∨ m₂ l = m l)
    {x y : HalfEdge V L} (h : D.Reach m₂ x y) : D.Reach m x y := by
  induction h with
  | refl => exact Reach.refl D m x
  | @tail b c _ hbc ih =>
    refine Reach.trans ih ?_
    rcases hbc with rfl | rfl
    · exact reach_pair D m b
    · rcases b with a | l
      · exact Reach.refl D m _
      · rcases hsub l with h | h
        · rw [legMap_inr, h]
          exact Reach.refl D m _
        · rw [legMap_inr, h]
          exact reach_legMap D m (Sum.inr l)

section reach

variable [DecidableEq V] [DecidableEq L]

/-- Every point of a chain of glued edges is joined to its start. -/
theorem reach_chase (D : Diagram V L) (m : L → L) :
    ∀ (n : ℕ) (y : HalfEdge V L), D.Reach m y (D.chase m n y)
  | 0, y => Reach.refl D m y
  | n + 1, y => by
    by_cases hy : legMap m y = y
    · rw [D.chase_of_fixed m _ hy]
      exact Reach.refl D m y
    · rw [D.chase_succ_of_ne m n hy]
      exact ((reach_legMap D m y).trans (reach_pair D m _)).trans (reach_chase D m n _)

/-- A chain that reaches, by steps across a glued leg and along the next edge, a half-edge that
the matching does not move, ends at some step. -/
theorem exists_chase_fixed_of_iterate (D : Diagram V L) (m : L → L) :
    ∀ (n : ℕ) (z : HalfEdge V L),
      legMap m ((fun w => D.pair (legMap m w))^[n] z) = (fun w => D.pair (legMap m w))^[n] z →
      ∃ n', legMap m (D.chase m n' z) = D.chase m n' z
  | 0, z, h => ⟨0, h⟩
  | n + 1, z, h => by
    by_cases hz : legMap m z = z
    · exact ⟨0, hz⟩
    · rw [Function.iterate_succ_apply] at h
      obtain ⟨n', hn'⟩ := exists_chase_fixed_of_iterate D m n _ h
      exact ⟨n' + 1, by rw [D.chase_succ_of_ne m n' hz]; exact hn'⟩

variable [Fintype L]

/-- The far end of the chain of glued edges from a half-edge is joined to it. -/
theorem reach_glueEnd (D : Diagram V L) (m : L → L) (x : HalfEdge V L) :
    D.Reach m x (D.glueEnd m x) :=
  (reach_pair D m x).trans (reach_chase D m _ _)

omit [DecidableEq V] [DecidableEq L] [Fintype L] in
/-- For an involution `m` of the legs, written as a permutation `γ` of the half-edges, a
half-edge joined to a half-edge `x` that `m` does not move lies in the orbit of `x` under the
rotation `pair * γ`. -/
theorem Reach.sameCycle {D : Diagram V L} {m : L → L} {γ : Equiv.Perm (HalfEdge V L)}
    (hγ : ∀ z, γ z = legMap m z) (hm : ∀ l, m (m l) = l) {x y : HalfEdge V L}
    (hx : legMap m x = x) (h : D.Reach m x y) : (D.pair * γ).SameCycle x y := by
  have hγγ : ∀ z, γ (γ z) = z := fun z => by rw [hγ, hγ, legMap_legMap hm]
  have hxγ : γ x = x := by rw [hγ, hx]
  induction h with
  | refl => exact Equiv.Perm.SameCycle.refl _ _
  | @tail b c _ hbc ih =>
    obtain ⟨i, rfl⟩ := ih
    have h1 := HalfTurn.gamma_zpow_apply D.pair_pair hγγ hxγ i
    rcases hbc with rfl | rfl
    · refine ⟨1 - i, ?_⟩
      have h2 : D.pair (((D.pair * γ) ^ i) x) = (D.pair * γ) (γ (((D.pair * γ) ^ i) x)) := by
        rw [Equiv.Perm.mul_apply, hγγ]
      rw [h2, h1, ← Equiv.Perm.mul_apply, ← zpow_one_add, sub_eq_add_neg]
    · exact ⟨-i, by rw [← hγ, h1]⟩

variable [Finite V]

/-- For an involution `m` of the legs, the far end of the chain from a half-edge `x` that `m`
does not move is the only other such half-edge joined to `x`. -/
theorem glueEnd_eq_of_reach (D : Diagram V L) {m : L → L} (hm : ∀ l, m (m l) = l)
    {x y : HalfEdge V L} (hx : legMap m x = x) (hy : legMap m y = y) (hxy : y ≠ x)
    (h : D.Reach m x y) : D.glueEnd m x = y := by
  have hγ : ∀ z, (Function.Involutive.toPerm (legMap m) (legMap_legMap (V := V) hm)) z
      = legMap m z := fun z => rfl
  have hγγ : ∀ z, (Function.Involutive.toPerm (legMap m) (legMap_legMap (V := V) hm))
      ((Function.Involutive.toPerm (legMap m) (legMap_legMap hm)) z) = z :=
    fun z => legMap_legMap hm z
  rcases HalfTurn.eq_or_eq_halfTurn D.pair_pair hγγ D.pair_ne hx hy (h.sameCycle hγ hm hx)
    with h' | h'
  · exact absurd h' hxy
  · rw [D.glueEnd_eq_halfTurn hγ hm hx]
    exact h'.symm

/-- For an involution `m` of the legs, no closed circle arises exactly when every leg is joined
to a half-edge that `m` does not move. -/
theorem glueProper_iff_reach (D : Diagram V L) {m : L → L} (hm : ∀ l, m (m l) = l) :
    D.GlueProper m ↔ ∀ l : L, ∃ y, legMap m y = y ∧ D.Reach m (Sum.inr l) y := by
  constructor
  · intro h l
    exact ⟨_, h l, reach_chase D m _ _⟩
  · intro h
    refine D.glueProper_of_forall_exists (Function.LeftInverse.injective hm) fun l => ?_
    obtain ⟨y, hy, hr⟩ := h l
    have hγ : ∀ z, (Function.Involutive.toPerm (legMap m) (legMap_legMap (V := V) hm)) z
        = legMap m z := fun z => rfl
    obtain ⟨n, hn⟩ := ((hr.symm hm).sameCycle hγ hm hy).symm.exists_nat_pow_eq
    refine D.exists_chase_fixed_of_iterate m n _ ?_
    have hiter : (fun w => D.pair (legMap m w))^[n] (Sum.inr l) = y := by
      rw [← hn, ← Equiv.Perm.iterate_eq_pow]
      rfl
    rw [hiter]
    exact hy

end reach

section twoStage

/-- A map `m₂` of the legs that moves a leg only to where `m` moves it leaves alone what `m`
leaves alone. -/
theorem legMap_eq_self_of_sub {m m₂ : L → L} (hsub : ∀ l, m₂ l = l ∨ m₂ l = m l)
    {z : HalfEdge V L} (hz : legMap m z = z) : legMap m₂ z = z := by
  rcases z with a | l
  · rfl
  · rcases hsub l with h | h
    · exact congrArg Sum.inr h
    · rw [legMap_inr, h]
      exact hz

/-- A map `m₂` of the legs that moves a leg only to where `m` moves it agrees with `m` on the
half-edges that it moves. -/
theorem legMap_eq_of_sub_of_ne {m m₂ : L → L} (hsub : ∀ l, m₂ l = l ∨ m₂ l = m l)
    {z : HalfEdge V L} (hz : legMap m₂ z ≠ z) : legMap m z = legMap m₂ z := by
  rcases z with a | l
  · rfl
  · rcases hsub l with h | h
    · exact absurd (congrArg Sum.inr h) hz
    · rw [legMap_inr, legMap_inr, h]

variable {V' L' : Type*} [DecidableEq V] [DecidableEq L] [Fintype L] [Finite V]
  [DecidableEq V'] [DecidableEq L'] [Fintype L'] [Finite V']
  (G : Diagram V L) (G' : Diagram V' L') {m m₂ : L → L} {m' : L' → L'}
  (hm : ∀ l, m (m l) = l) (hm₂ : ∀ l, m₂ (m₂ l) = l) (hm' : ∀ l, m' (m' l) = l)
  (hsub : ∀ l, m₂ l = l ∨ m₂ l = m l)
  (j : HalfEdge V' L' → HalfEdge V L) (hj : Function.Injective j)
  (hfix : ∀ a, legMap m₂ (j a) = j a)
  (hsurj : ∀ z, legMap m₂ z = z → ∃ a, j a = z)
  (hpair : ∀ a, j (G'.pair a) = G.glueEnd m₂ (j a))
  (hleg : ∀ a, j (legMap m' a) = legMap m (j a))

omit [Finite V] [DecidableEq V'] [DecidableEq L'] [Fintype L'] [Finite V'] in
include hsub hpair hleg in
/-- Half-edges joined in the graph glued along `m₂` are joined in the original graph along
`m`. -/
theorem reach_two_stage {a b : HalfEdge V' L'} (h : G'.Reach m' a b) :
    G.Reach m (j a) (j b) := by
  induction h with
  | refl => exact Reach.refl G m _
  | @tail b c _ hbc ih =>
    refine ih.trans ?_
    rcases hbc with rfl | rfl
    · rw [hpair]
      exact (reach_glueEnd G m₂ (j b)).mono hsub
    · rw [hleg]
      exact reach_legMap G m (j b)

include hm hm' hsub hj hpair hleg in
/-- Gluing in two stages. Let `m` be an involution of the legs of `G` and `m₂` an involution
that glues some of the pairs of legs glued by `m` and moves no other leg. Let `G'` be the graph
obtained from `G` by gluing along `m₂`, presented through an injective map `j` of its
half-edges onto the half-edges of `G` that `m₂` does not move, and let `m'` be the involution of
its legs that `m` induces. Then gluing `G'` along `m'` gives the same far ends as gluing `G`
along `m` at once. -/
theorem glueEnd_two_stage {a : HalfEdge V' L'} (ha : legMap m' a = a) :
    G.glueEnd m (j a) = j (G'.glueEnd m' a) := by
  obtain ⟨h1, -, h3⟩ := G'.glueValid_of_involutive hm' a ha
  have hja : legMap m (j a) = j a := by rw [← hleg, ha]
  have hjy : legMap m (j (G'.glueEnd m' a)) = j (G'.glueEnd m' a) := by rw [← hleg, h1]
  exact G.glueEnd_eq_of_reach hm hja hjy (fun h => h3 (hj h))
    (reach_two_stage G G' hsub j hpair hleg (reach_glueEnd G' m' a))

include hm hm₂ hm' hsub hj hfix hsurj hpair hleg in
/-- Gluing at once closes no circle exactly when neither of the two stages does. -/
theorem glueProper_two_stage :
    G.GlueProper m ↔ G.GlueProper m₂ ∧ G'.GlueProper m' := by
  constructor
  · intro h
    have h' := (G.glueProper_iff_reach hm).mp h
    have hall : ∀ z : HalfEdge V L, ∃ y, legMap m y = y ∧ G.Reach m z y := by
      rintro (a | l)
      · exact ⟨_, rfl, Reach.refl G m _⟩
      · exact h' l
    constructor
    · -- a chain along `m` to a half-edge left alone contains a chain along `m₂` to one
      rw [G.glueProper_iff_reach hm₂]
      intro l
      obtain ⟨y, hy, hr⟩ := h' l
      have key : ∀ a, G.Reach m a y → ∃ z, legMap m₂ z = z ∧ G.Reach m₂ a z := by
        intro a har
        induction har using Relation.ReflTransGen.head_induction_on with
        | refl => exact ⟨y, legMap_eq_self_of_sub hsub hy, Reach.refl G m₂ _⟩
        | @head a b hab _ ih =>
          obtain ⟨z, hz, hbz⟩ := ih
          rcases hab with rfl | rfl
          · exact ⟨z, hz, (reach_pair G m₂ a).trans hbz⟩
          · by_cases ha : legMap m₂ a = a
            · exact ⟨a, ha, Reach.refl G m₂ _⟩
            · rw [legMap_eq_of_sub_of_ne hsub ha] at hbz
              exact ⟨z, hz, (reach_legMap G m₂ a).trans hbz⟩
      exact key _ hr
    · -- a chain along `m` between half-edges of the glued graph contracts to a chain there
      rw [G'.glueProper_iff_reach hm']
      intro l'
      obtain ⟨y, hy, hr⟩ := hall (j (Sum.inr l'))
      obtain ⟨b₀, rfl⟩ := hsurj y (legMap_eq_self_of_sub hsub hy)
      have hb₀ : legMap m' b₀ = b₀ := hj (by rw [hleg, hy])
      have hends : ∀ b c : HalfEdge V' L', G.Reach m₂ (j c) (j b) → G'.Reach m' b c := by
        intro b c hcb
        rcases eq_or_ne b c with rfl | hne
        · exact Reach.refl G' m' _
        · have h1 := G.glueEnd_eq_of_reach hm₂ (hfix c) (hfix b) (fun h => hne (hj h)) hcb
          rw [← hpair] at h1
          rw [← hj h1]
          exact (reach_pair G' m' c).symm hm'
      have key : ∀ w, G.Reach m (j (Sum.inr l')) w →
          ∃ b, G.Reach m₂ w (j b) ∧ G'.Reach m' (Sum.inr l') b := by
        intro w hw
        induction hw with
        | refl => exact ⟨_, Reach.refl G m₂ _, Reach.refl G' m' _⟩
        | @tail w w' _ hww' ih =>
          obtain ⟨b, hwb, hab⟩ := ih
          rcases hww' with rfl | rfl
          · exact ⟨b, ((reach_pair G m₂ w).symm hm₂).trans hwb, hab⟩
          · by_cases hw2 : legMap m₂ w = w
            · obtain ⟨c, rfl⟩ := hsurj w hw2
              refine ⟨legMap m' c, ?_, hab.trans ((hends b c hwb).trans (reach_legMap G' m' c))⟩
              rw [hleg]
              exact Reach.refl G m₂ _
            · rw [legMap_eq_of_sub_of_ne hsub hw2]
              exact ⟨b, ((reach_legMap G m₂ w).symm hm₂).trans hwb, hab⟩
      obtain ⟨b, hb, hab⟩ := key _ hr
      exact ⟨b₀, hb₀, hab.trans (hends b b₀ hb)⟩
  · rintro ⟨h2, h'⟩
    rw [G.glueProper_iff_reach hm]
    intro l
    obtain ⟨z, hz, hlz⟩ := (G.glueProper_iff_reach hm₂).mp h2 l
    obtain ⟨a, rfl⟩ := hsurj z hz
    have hab : ∃ b, legMap m' b = b ∧ G'.Reach m' a b := by
      rcases a with a | l'
      · exact ⟨_, rfl, Reach.refl G' m' _⟩
      · exact (G'.glueProper_iff_reach hm').mp h' l'
    obtain ⟨b, hb, hab⟩ := hab
    exact ⟨j b, by rw [← hleg, hb],
      (hlz.mono hsub).trans (reach_two_stage G G' hsub j hpair hleg hab)⟩

end twoStage

end Diagram

end Jacobi
