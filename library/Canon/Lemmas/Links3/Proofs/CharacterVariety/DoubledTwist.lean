/-
The twists of a doubled disc with holes as official Dehn twists.
-/
import Canon.Lemmas.Links3.Proofs.CharacterVariety.SurfaceTuples
import Canon.Published3.CharacterVariety.DehnTwist
import Canon.Surface.ConjugacyProblem.Proofs.Maximal.Algebra

/-!
# Twists of a doubled disc with holes

A closed surface of genus `g` is the double of a disc with `g` holes.  Some proofs use the values
`x i`, `s i` of a representation of its group at the loops around the holes and the arcs across
them, and the twists `Twist.self` of such tuples along three families of curves: the holes, the
curves around the first holes on the upper sheet, and the curves around the last holes on the lower
sheet.  Officially a Dehn twist `Published3.dehnTwistRepresentation` is given by standard
generators of the group of the surface, one of which is the curve.

Each twist of the first kind is an official Dehn twist: the curve is freely homotopic to one of
suitable standard generators, for which the official twist is the given one on all
representations.  The only exceptions are the curves around no hole, which bound a disc and whose
twists do nothing.

## Main results

* `exists_dehnTwistRepresentation`: the twists are official Dehn twists about the same curves.
* `self_inner_zero`, `self_outer_self`: the twists along the two trivial curves.
-/

open scoped commutatorElement
open Canon.SurfaceWord Canon.CharacterVariety.HandlebodyDensity

namespace Published3.Links.DoubledTwist

open SurfaceTuples

universe u

variable {g : ℕ}

/-- The representation after a Dehn twist is determined by its values at the standard
generators. -/
theorem eq_dehnTwistRepresentation {π G : Type*} [Group π] [Group G] (ψ : SurfaceGroup g ≃* π)
    (i : Fin g) {ρ σ : π →* G} (hl : ∀ k, σ (ψ (.of (.inl k))) = ρ (ψ (.of (.inl k))))
    (hr : ∀ k, σ (ψ (.of (.inr k))) = ρ (ψ (.of (.inr k))) *
      if k = i then (ρ (ψ (.of (.inl i))))⁻¹ else 1) :
    σ = dehnTwistRepresentation ψ i ρ := by
  refine MonoidHom.ext fun y => ?_
  obtain ⟨x, rfl⟩ := ψ.surjective y
  simp only [dehnTwistRepresentation, MonoidHom.comp_apply, MonoidHom.coe_coe,
    MulEquiv.symm_apply_apply]
  refine DFunLike.congr_fun (f := σ.comp ψ.toMonoidHom) ?_ x
  refine (Equiv.symm_apply_eq _).1 (Subtype.ext (funext fun k => ?_))
  obtain rfl | hk := eq_or_ne k i
  · simp only [Function.update_self]
    exact Prod.ext (hl k) ((hr k).trans (by rw [if_pos rfl]; rfl))
  · simp only [Function.update_of_ne hk]
    exact Prod.ext (hl k) ((hr k).trans (by rw [if_neg hk, mul_one]; rfl))

/-- Pairs of elements that generate the surface group and satisfy the relation are standard
generators. -/
theorem exists_mulEquiv
    {x : Fin g → PresentedGroup {orientableWord g} × PresentedGroup {orientableWord g}}
    (hx : (List.ofFn fun k => ⁅(x k).1, (x k).2⁆).prod = 1)
    (h : ∀ K : Subgroup (PresentedGroup {orientableWord g}),
      (∀ k, (x k).1 ∈ K ∧ (x k).2 ∈ K) → K = ⊤) :
    ∃ ψ : SurfaceGroup g ≃* PresentedGroup {orientableWord g},
      ∀ k, ψ (.of (.inl k)) = (x k).1 ∧ ψ (.of (.inr k)) = (x k).2 := by
  let f := surfaceRepresentationEquiv g _ ⟨x, hx⟩
  have hf (k) : f (.of (.inl k)) = (x k).1 ∧ f (.of (.inr k)) = (x k).2 :=
    Prod.ext_iff.1 <| congrFun (congrArg Subtype.val
      ((surfaceRepresentationEquiv g _).symm_apply_apply ⟨x, hx⟩)) k
  have hs : Function.Surjective f :=
    MonoidHom.range_eq_top.1 (h _ fun k => ⟨⟨_, (hf k).1⟩, ⟨_, (hf k).2⟩⟩)
  have hb := NormalSurfaces.Conjugacy.surfaceGroup_bijective_of_surjective
    (f := f.comp (surfaceGroupEquiv g).symm.toMonoidHom)
    (hs.comp (surfaceGroupEquiv g).symm.surjective)
  exact ⟨.ofBijective f ((Function.Bijective.of_comp_iff f
    (surfaceGroupEquiv g).symm.bijective).1 hb), hf⟩

section Tuples

variable {π : Type*} [Group π]

/-- Products of elements of a subgroup are in it. -/
theorem prefixProd_mem {K : Subgroup π} {x : ℕ → π} {n : ℕ} (h : ∀ k < n, x k ∈ K) :
    prefixProd x n ∈ K := by
  induction n with
  | zero => exact one_mem K
  | succ n ih => exact mul_mem (ih fun k hk => h k (hk.trans n.lt_succ_self)) (h n n.lt_succ_self)

/-- A product splits after the first factors. -/
theorem prefixProd_add (x : ℕ → π) (j l : ℕ) :
    prefixProd x (j + l) = prefixProd x j * prefixProd (fun k => x (j + k)) l := by
  induction l with
  | zero => simp
  | succ l ih => rw [← add_assoc, prefixProd_succ, prefixProd_succ, ih, mul_assoc]

/-- The product of the last factors. -/
theorem suffixProd_eq (x : ℕ → π) {j l : ℕ} (h : g = j + l + 1) :
    suffixProd g x j = prefixProd (fun k => x (j + k)) (l + 1) := by
  rw [suffixProd, h, add_assoc, prefixProd_add, inv_mul_cancel_left]

/-- The entries of the tuple before `g` generate the group. -/
def Generates (g : ℕ) (P : Tuple π) : Prop :=
  ∀ K : Subgroup π, (∀ k < g, P.x k ∈ K ∧ P.s k ∈ K) → K = ⊤

/-- The tuple of the surface with its two sheets exchanged. -/
def mirror (P : Tuple π) : Tuple π := ⟨P.y, fun k => (P.s k)⁻¹⟩

/-- Its lower loops are the upper loops. -/
theorem y_mirror (P : Tuple π) : (mirror P).y = P.x :=
  funext fun k => by simp [Tuple.y, mirror, mul_assoc]

/-- The entries of a tuple are products of its standard generators. -/
theorem mem_of_standard_mem {K : Subgroup π} {P : Tuple π} (h : ∀ p, P.standard g p ∈ K) :
    ∀ k < g, P.x k ∈ K ∧ P.s k ∈ K := fun k hk => by
  have e := ofStandard_map K.subtype g fun p => ⟨_, h p⟩
  rw [← (ofStandard_standard g P).1 k hk, ← (ofStandard_standard g P).2 k hk]
  exact e ▸ ⟨Subtype.prop _, Subtype.prop _⟩

/-- The curve on the upper sheet around the holes from the `j`-th to the `(j + l)`-th. -/
def block (R : Tuple π) (j l : ℕ) : π := prefixProd (fun k => R.x (j + k)) (l + 1)

/-- The loops around all these holes but the last, taken across that hole. -/
def across (R : Tuple π) (j l : ℕ) : π :=
  prefixProd (fun k => R.s (j + l) * R.x (j + k) * (R.s (j + l))⁻¹) l

/-- The curve in terms of the loops across the last hole. -/
theorem block_eq (R : Tuple π) (j l : ℕ) :
    block R j l = (R.s (j + l))⁻¹ * across R j l * R.y (j + l) * R.s (j + l) := by
  rw [block, prefixProd_succ, across, prefixProd_conj, Tuple.y]
  group

/-- A tuple for which the curve around these holes is a hole. -/
def around (R : Tuple π) (j l : ℕ) : Tuple π where
  x k := if k < j + l then R.y k else if k = j + l then R.y k * across R j l else
    (across R j l)⁻¹ * R.y k * across R j l
  s k := if k < j then (R.s k)⁻¹ else if k < j + l then R.s (j + l) * (R.s k)⁻¹ else
    (across R j l)⁻¹ * (R.s k)⁻¹ * across R j l

/-- The lower loops of that tuple. -/
theorem y_around (R : Tuple π) (j l k : ℕ) :
    (around R j l).y k = if k < j then R.x k else
      if k < j + l then R.s (j + l) * R.x k * (R.s (j + l))⁻¹ else
        (across R j l)⁻¹ * (if k = j + l then block R j l else R.x k) * across R j l := by
  rw [Tuple.y, block_eq]
  simp only [around]
  rcases lt_trichotomy k (j + l) with h | rfl | h
  · by_cases h' : k < j
    · simp [h, h', Tuple.y, mul_assoc]
    · simp [h, h', Tuple.y, mul_assoc]
  · simp [mul_assoc]
  · simp [h.not_gt, h.ne', (le_self_add.trans_lt h).not_gt, Tuple.y, mul_assoc]

/-- It satisfies the relation. -/
theorem relation_around {R : Tuple π} (hR : R.Relation g) {j l : ℕ} (h : j + l < g) :
    (around R j l).Relation g := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt h
  have h1 : prefixProd (around R j l).x (j + l + 1) =
      prefixProd R.y (j + l + 1) * across R j l := by
    rw [prefixProd_succ, prefixProd_succ,
      prefixProd_congr (x := (around R j l).x) (y := R.y) fun k hk => if_pos hk]
    simp [around, mul_assoc]
  have h2 : prefixProd (around R j l).y (j + l + 1) =
      prefixProd R.x (j + l + 1) * across R j l := by
    have h3 : prefixProd (around R j l).y j = prefixProd R.x j :=
      prefixProd_congr fun k hk => by rw [y_around, if_pos hk]
    have h4 : prefixProd (fun k => (around R j l).y (j + k)) l = across R j l :=
      prefixProd_congr fun k hk => by simp [y_around, hk]
    rw [prefixProd_succ, prefixProd_add, h3, h4, y_around, add_assoc, prefixProd_add]
    simp [block, mul_assoc]
  have h5 (x z : ℕ → π) (hx : ∀ k > j + l, x k = (across R j l)⁻¹ * z k * across R j l) :
      prefixProd (fun k => x (j + l + 1 + k)) r =
        (across R j l)⁻¹ * prefixProd (fun k => z (j + l + 1 + k)) r * across R j l := by
    have := prefixProd_conj (across R j l)⁻¹ (fun k => z (j + l + 1 + k)) r
    rw [inv_inv] at this
    rw [← this]
    exact prefixProd_congr fun k hk => hx _ (by omega)
  rw [Tuple.Relation, add_right_comm, prefixProd_add _ (j + l + 1),
    prefixProd_add _ (j + l + 1)] at hR ⊢
  rw [h1, h2, h5 (around R j l).x R.y fun k hk => ?_, h5 (around R j l).y R.x fun k hk => ?_]
  · simp [← mul_assoc, hR]
  · simp [y_around, hk.not_gt, hk.ne', (le_self_add.trans_lt hk).not_gt]
  · simp [around, hk.not_gt, hk.ne']

/-- It generates the group. -/
theorem generates_around {R : Tuple π} (hR : Generates g R) {j l : ℕ} (h : j + l < g) :
    Generates g (around R j l) := fun K hK => hR K fun k hk => by
  have hy (k : ℕ) (hk : k < g) : (around R j l).y k ∈ K :=
    mul_mem (mul_mem (hK k hk).2 (hK k hk).1) (inv_mem (hK k hk).2)
  have hZ : across R j l ∈ K := prefixProd_mem fun k hk => by
    have := hy (j + k) (by omega)
    simpa [y_around, hk] using this
  have hs : R.s (j + l) ∈ K := by
    have := (hK _ h).2
    simpa [around, K.mul_mem_cancel_left, K.mul_mem_cancel_right, hZ] using this
  have hsk : R.s k ∈ K := by
    have := (hK _ hk).2
    simp only [around] at this
    split_ifs at this <;>
    simpa [around, K.mul_mem_cancel_left, K.mul_mem_cancel_right, hZ, hs] using this
  have hyk : R.y k ∈ K := by
    have := (hK _ hk).1
    simp only [around] at this
    split_ifs at this <;>
    simpa [around, K.mul_mem_cancel_left, K.mul_mem_cancel_right, hZ, hs] using this
  exact ⟨by simpa [Tuple.y, K.mul_mem_cancel_left, K.mul_mem_cancel_right, hsk] using hyk, hsk⟩

end Tuples

/-- The loops and arcs generate the surface group. -/
theorem generates_universalTuple (g : ℕ) : Generates g (universalTuple g) := fun K hK => by
  rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨p, rfl⟩
  rw [← standard_ofStandard g PresentedGroup.of]
  have hV := prefixProd_mem fun k (hk : k < p.1) => (hK k (hk.trans p.1.2)).1
  refine mul_mem (mul_mem hV ?_) (inv_mem hV)
  split_ifs
  exacts [(hK _ p.1.2).2, (hK _ p.1.2).1]

/-- For every tuple of loops and arcs there are standard generators for which the official twist is
the twist along a hole. -/
theorem exists_of_tuple {Q : Tuple (PresentedGroup {orientableWord g})} (hQ : Q.Relation g)
    (hg : Generates g Q) (i : Fin g) :
    ∃ ψ : SurfaceGroup g ≃* PresentedGroup {orientableWord g},
      IsConj (ψ (.of (.inl i))) (Q.x i) ∧
      ∀ {G : Type u} [Group G] {ρ σ : PresentedGroup {orientableWord g} →* G},
        (∀ k < g, σ (Q.x k) = ρ (Q.x k)) →
        (∀ k < g, σ (Q.s k) = ρ (Q.s k) * if k = i then ρ (Q.x k) else 1) →
        σ = dehnTwistRepresentation ψ i ρ := by
  let V (k : ℕ) := prefixProd Q.x k
  obtain ⟨ψ, hψ⟩ := exists_mulEquiv (x := fun k => if k = i then
      (V k * Q.y k * (V k)⁻¹, V k * (Q.s k)⁻¹ * (V k)⁻¹) else standardPairs g Q k) (by
    refine .trans (congrArg _ (congrArg _ (funext fun k => ?_))) ((relation_iff Q).1 hQ)
    split_ifs with hk
    · simp only [standardPairs, Tuple.standard, Tuple.y, V, commutatorElement_def, if_true,
        one_ne_zero, if_false]
      group
    · rfl) fun K hK => hg K (mem_of_standard_mem fun ⟨k, b⟩ => by
      have h := hK k
      split_ifs at h with hk
      · subst hk
        fin_cases b
        · simpa [Tuple.standard, V, mul_assoc] using inv_mem h.2
        · simpa [Tuple.standard, Tuple.y, V, mul_assoc] using
            mul_mem (mul_mem h.2 h.1) (inv_mem h.2)
      · fin_cases b
        exacts [h.1, h.2])
  · refine ⟨ψ, ?_, fun {G} _ ρ σ hx hs => ?_⟩
    · rw [(hψ i).1, if_pos rfl]
      exact isConj_iff.2 ⟨(V i * Q.s i)⁻¹, by rw [Tuple.y]; group⟩
    have hV (k : Fin g) : σ (V k) = ρ (V k) := by
      simp only [V, map_prefixProd]
      exact prefixProd_congr fun l hl => hx l (hl.trans k.2)
    refine eq_dehnTwistRepresentation ψ i (fun k => ?_) fun k => ?_
    · rw [(hψ k).1]
      split_ifs with hk
      · subst hk
        simp only [Tuple.y, map_mul, map_inv, hV, hs _ k.2, hx _ k.2, if_true]
        group
      · simp [standardPairs, Tuple.standard, V, hs _ k.2, hV, Fin.val_inj, hk]
    · rw [(hψ k).2]
      split_ifs with hk
      · subst hk
        simp only [(hψ k).1, Tuple.y, map_mul, map_inv, hV, hs _ k.2, if_true]
        group
      · simp [standardPairs, Tuple.standard, V, hx _ k.2, hV]

/-- For every tuple of loops and arcs there are standard generators for which the official twist is
the twist along a curve around consecutive holes. -/
theorem exists_of_block {R : Tuple (PresentedGroup {orientableWord g})} (hR : R.Relation g)
    (hg : Generates g R) {j l : ℕ} (h : j + l < g) :
    ∃ (ψ : SurfaceGroup g ≃* PresentedGroup {orientableWord g}) (i : Fin g),
      IsConj (ψ (.of (.inl i))) (block R j l) ∧
      ∀ {G : Type u} [Group G] {ρ σ : PresentedGroup {orientableWord g} →* G},
        (∀ k < g, σ (R.x k) = if j ≤ k ∧ k ≤ j + l then
          ρ (block R j l) * ρ (R.x k) * (ρ (block R j l))⁻¹ else ρ (R.x k)) →
        (∀ k < g, σ (R.s k) = if j ≤ k ∧ k ≤ j + l then
          ρ (R.s k) * (ρ (block R j l))⁻¹ else ρ (R.s k)) →
        σ = dehnTwistRepresentation ψ i ρ := by
  obtain ⟨ψ, h1, h2⟩ := exists_of_tuple (relation_around hR h) (generates_around hg h) ⟨j + l, h⟩
  refine ⟨ψ, ⟨j + l, h⟩, h1.trans ?_, fun {G} _ ρ σ hx hs => ?_⟩
  · have : (around R j l).y (j + l) = (across R j l)⁻¹ * block R j l * across R j l := by
      simp [y_around]
    exact .trans (isConj_iff.2 ⟨(around R j l).s (j + l), this⟩)
      (isConj_iff.2 ⟨across R j l, by group⟩)
  have hy (k : ℕ) (hk : k < g) : σ (R.y k) = ρ (R.y k) := by
    simp only [Tuple.y, map_mul, map_inv, hx k hk, hs k hk]
    split_ifs <;> group
  have hZ : σ (across R j l) = ρ (across R j l) := by
    simp only [across, map_prefixProd]
    refine prefixProd_congr fun k hk => ?_
    simp [hx (j + k) (by omega), hs _ h, hk.le, mul_assoc]
  refine h2 (fun k hk => ?_) fun k hk => ?_
  · simp only [around]
    split_ifs <;> simp [hy k hk, hZ]
  · simp only [around]
    rcases lt_trichotomy k (j + l) with h' | rfl | h'
    · by_cases h'' : k < j
      · simp [h'', hs k hk, h'.ne]
      · simp [h', h'', hs k hk, hs _ h, h'.ne, h'.le, not_lt.1 h'', mul_assoc]
    · simp [hs _ h, hZ, block_eq, mul_assoc]
    · simp [h'.not_gt, h'.ne', (le_self_add.trans_lt h').not_gt, hs k hk, hZ, h'.not_ge]

/-- The tuple with its sheets exchanged satisfies the relation. -/
theorem relation_mirror {π : Type*} [Group π] {P : Tuple π} (hP : P.Relation g) :
    (mirror P).Relation g := by
  rw [Tuple.Relation, y_mirror]
  exact hP.symm

/-- The tuple with its sheets exchanged generates the group. -/
theorem generates_mirror {π : Type*} [Group π] {P : Tuple π} (hP : Generates g P) :
    Generates g (mirror P) := fun K hK => hP K fun k hk => by
  have hs : P.s k ∈ K := by simpa [mirror] using (hK k hk).2
  exact ⟨by simpa [mirror, Tuple.y, K.mul_mem_cancel_left, K.mul_mem_cancel_right, hs] using
    (hK k hk).1, hs⟩

/-- The values of a representation given by a tuple. -/
theorem representationOfTuple_apply {G : Type*} [Group G] (P : Tuple G) (hP : P.Relation g) {k : ℕ}
    (hk : k < g) :
    representationOfTuple P hP ((universalTuple g).x k) = P.x k ∧
      representationOfTuple P hP ((universalTuple g).s k) = P.s k ∧
      representationOfTuple P hP ((universalTuple g).y k) = P.y k := by
  have hx : representationOfTuple P hP ((universalTuple g).x k) = P.x k :=
    (universalTuple_map P hP).1 k hk
  have hs : representationOfTuple P hP ((universalTuple g).s k) = P.s k :=
    (universalTuple_map P hP).2 k hk
  exact ⟨hx, hs, by simp only [Tuple.y, map_mul, map_inv, hx, hs]⟩

/-- **The twists of the doubled disc are official Dehn twists.** -/
theorem exists_dehnTwistRepresentation {τ : Twist} (hτ : τ.Valid g) (h0 : τ ≠ .inner 0)
    (h1 : τ ≠ .outer g) :
    ∃ (ψ : SurfaceGroup g ≃* PresentedGroup {orientableWord g}) (i : Fin g),
      IsConj (ψ (.of (.inl i))) (τ.center g (universalTuple g)) ∧
      ∀ {G : Type u} [Group G] (P : Tuple G) (hP : P.Relation g),
        representationOfTuple (τ.self g P) (Twist.relation_act hτ (.refl _) hP) =
          dehnTwistRepresentation ψ i (representationOfTuple P hP) := by
  have hU := relation_universalTuple (g := g)
  have hgU := generates_universalTuple g
  cases τ with
  | handle i =>
    obtain ⟨ψ, k, hk, h⟩ := exists_of_block (relation_mirror hU) (generates_mirror hgU)
      (show i + 0 < g from hτ)
    have hb : block (mirror (universalTuple g)) i 0 = (universalTuple g).y i := one_mul _
    refine ⟨ψ, k, hk.trans ?_, fun {G} _ P hP => h (fun k hk => ?_) fun k hk => ?_⟩
    · exact isConj_comm.1 (isConj_iff.2 ⟨(universalTuple g).s i, hb.symm⟩)
    all_goals
      have h1 := representationOfTuple_apply P hP hk
      have h2 := representationOfTuple_apply (Twist.self g _ P)
        (Twist.relation_act hτ (.refl _) hP) hk
      rw [hb, (representationOfTuple_apply P hP hτ).2.2]
      simp only [mirror, map_inv, h1, h2, add_zero, ← le_antisymm_iff]
      obtain rfl | hi := eq_or_ne i k
      · simp [Tuple.y, Twist.self, Twist.act, Twist.center, mul_assoc]
      · simp [Tuple.y, Twist.self, Twist.act, hi, hi.symm]
  | inner j =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero fun h => h0 (congrArg _ h)
    obtain ⟨ψ, k, hk, h⟩ := exists_of_block hU hgU (show 0 + l < g by rw [zero_add]; exact hτ)
    have hb : block (universalTuple g) 0 l = prefixProd (universalTuple g).x (l + 1) := by
      simp only [block, zero_add]
    refine ⟨ψ, k, hk.trans (hb ▸ .refl _), fun {G} _ P hP => ?_⟩
    have hP' : representationOfTuple P hP (block (universalTuple g) 0 l) =
        prefixProd P.x (l + 1) := by
      rw [hb, map_prefixProd]
      exact prefixProd_congr fun k hk => (representationOfTuple_apply P hP (hk.trans_le hτ)).1
    refine h (fun k hk => ?_) fun k hk => ?_
    all_goals
      have h1 := representationOfTuple_apply P hP hk
      have h2 := representationOfTuple_apply (Twist.self g _ P)
        (Twist.relation_act hτ (.refl _) hP) hk
      simp only [hP', h1, h2, zero_add, zero_le, true_and, ← Nat.lt_succ_iff]
      rfl
  | outer j =>
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_lt (lt_of_le_of_ne hτ fun h => h1 (congrArg _ h))
    obtain ⟨ψ, k, hk, h⟩ := exists_of_block (relation_mirror hU) (generates_mirror hgU)
      (show j + l < g by omega)
    refine ⟨ψ, k, hk.trans ?_, fun {G} _ P hP => ?_⟩
    · rw [Twist.center, suffixProd_eq _ hl]
      exact .refl _
    have hP' : representationOfTuple P hP (block (mirror (universalTuple g)) j l) =
        suffixProd g P.y j := by
      rw [block, map_prefixProd, suffixProd_eq _ hl]
      exact prefixProd_congr fun k hk => (representationOfTuple_apply P hP (by omega)).2.2
    refine h (fun k hk => ?_) fun k hk => ?_
    all_goals
      have h1 := representationOfTuple_apply P hP hk
      have h2 := representationOfTuple_apply (Twist.self g _ P)
        (Twist.relation_act hτ (.refl _) hP) hk
      have hk' : k ≤ j + l := by omega
      rw [hP']
      simp only [mirror, map_inv, h1, h2, hk', and_true]
    · rw [Twist.self, Twist.y_outer]
      rfl
    · simp only [Twist.self, Twist.act]
      split_ifs
      exacts [mul_inv_rev _ _, rfl]

/-- The twist along the curve around none of the first holes does nothing. -/
theorem self_inner_zero {G : Type*} [Group G] (P : Tuple G) : (Twist.inner 0).self g P = P :=
  Twist.act_one _ P

/-- The twist along the curve around none of the last holes does nothing. -/
theorem self_outer_self {G : Type*} [Group G] (P : Tuple G) : (Twist.outer g).self g P = P := by
  rw [Twist.self, Twist.center, suffixProd_self, Twist.act_one]

end Published3.Links.DoubledTwist
