/-
Lemmas only: parities carried across the interior edges of a piece.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.Pieces
import Canon.Lemmas.FloerLinks.Detection.Forest.OddJoin
import Canon.Lemmas.FloerLinks.Detection.Forest.Plan
import Canon.Lemmas.FloerLinks.Detection.Tongue.BothSigns
import Canon.Lemmas.FloerLinks.Detection.Tongue.FinalSectors

/-!
# Carrying parities inside pieces

Give every vertex off the curve an owner, a square free at it.  Such a square is alone with its
sign on its sides at the vertex, so these sides are its own or are interior, shared by two squares
only.  An interior edge can give an odd number of points to each of its two squares.  If every
piece owns evenly many vertices this can be chosen so that every square gets evenly many.

## Main definitions

* `FloerLinks.Detection.IsInteriorSide`, `FloerLinks.Detection.interiorSides`

## Main results

* `FloerLinks.Detection.IsSampledChain.isAloneAt_of_isFreeAt`: free squares are alone.
* `FloerLinks.Detection.exists_sideBits`: bits on interior edges with given parities.
* `FloerLinks.Detection.exists_tongueShares`: bits when the owners of every piece are even.
-/

open Grid.Cubical Relation Finset

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace SameSector IsExposed)

variable {ι : Type*} {S : Finset Vertex} {next : Equiv.Perm Vertex} {sq : ι → Square}
  {τ : ι → ℤˣ}

/-- Two faces of one sector that run alike on an edge, from opposite sides round it, are seen
with different signs, so the sector does not see one sign. -/
theorem not_seesOneSign_of_alike {v : Vertex} {o o₁ o₂ : Lattice.Octant} {A p₁ p₂ : Plane}
    {t₁ t₂ : ι} (h₁ : sq t₁ = octantFace v o₁ p₁) (h₂ : sq t₂ = octantFace v o₂ p₂)
    (hs₁ : SameSector (Set.range sq) v o o₁) (hs₂ : SameSector (Set.range sq) v o o₂)
    (hp₁ : p₁ ≠ A) (hp₂ : p₂ ≠ A) (hside : o₂.side A = o₁.side A)
    (hturn : octantOrientation o₂ * planeTurn A p₂ = -(octantOrientation o₁ * planeTurn A p₁))
    (halike : edgeSign sq τ t₂ v (axisStep v A (o₁.side A)) =
      edgeSign sq τ t₁ v (axisStep v A (o₁.side A))) :
    ¬SeesOneSign sq τ v o := by
  refine not_seesOneSign_of_pair hs₁ h₁ hs₂ h₂ ?_
  rw [side_beq_negSide (r := A) hp₁ h₁, side_beq_negSide (r := A) hp₂ h₂, hside, halike, mul_assoc,
    mul_assoc, hturn]
  have hE : edgeSign sq τ t₁ v (axisStep v A (o₁.side A)) = 1 ∨
      edgeSign sq τ t₁ v (axisStep v A (o₁.side A)) = -1 := by
    refine (edgeSign_cases t₁ v _).resolve_left (mul_ne_zero (Units.ne_zero _) ?_)
    rw [h₁]
    rcases boundary_octantFace_units (v := v) hp₁ o₁ with e | e <;> rw [e] <;> norm_num
  have hpar : octantOrientation o₁ = 1 ∨ octantOrientation o₁ = -1 :=
    (by decide +kernel : ∀ o, octantOrientation o = 1 ∨ octantOrientation o = -1) o₁
  have ht : planeTurn A p₁ = 1 ∨ planeTurn A p₁ = -1 := by
    cases A <;> cases p₁ <;> simp [planeTurn]
  rcases hE with e | e <;> rcases hpar with e' | e' <;> rcases ht with e'' | e'' <;>
    simp [e, e', e'']

/-- A face fixes the sides of its octant on the axes in its plane. -/
theorem side_eq_of_octantFace_eq {v : Vertex} {o o' : Lattice.Octant} {p q : Plane} (hq : q ≠ p)
    (h : octantFace v o p = octantFace v o' p) : o.side q = o'.side q := by
  obtain ⟨i, j, k⟩ := o
  obtain ⟨i', j', k'⟩ := o'
  cases p <;> cases q <;> first
    | exact absurd rfl hq
    | (cases i <;> cases j <;> cases k <;> cases i' <;> cases j' <;> cases k' <;>
        simp [octantFace, Lattice.Octant.side, Vertex.ext_iff, sub_eq_add_neg] at h ⊢)

/-- The two faces of an octant at an edge turn opposite ways. -/
theorem corner_turn {A p q : Plane} (hp : p ≠ A) (hq : q ≠ A) (hpq : p ≠ q)
    (o : Lattice.Octant) :
    octantOrientation o * planeTurn A q = -(octantOrientation o * planeTurn A p) := by
  cases A <;> cases p <;> cases q <;> simp_all [planeTurn]

/-- A step turns the other way. -/
theorem flip_turn (A p q : Plane) (o : Lattice.Octant) :
    octantOrientation (o.flip q) * planeTurn A p = -(octantOrientation o * planeTurn A p) := by
  rw [octantOrientation_flip, neg_mul]

variable [Fintype ι] {lo hi : Vertex} {lev : ι → ℕ}

/-- **A free square is alone with its sign** on its sides at the vertex. -/
theorem IsSampledChain.isAloneAt_of_isFreeAt (h : IsSampledChain lo hi S next sq τ lev) {r : ι}
    {v w : Vertex} (hv : v ∉ S) (hf : IsFreeAt sq τ r v) (hr : edgeSign sq τ r v w ≠ 0) :
    IsAloneAt sq τ r v w := by
  refine ⟨hr, fun x hx => by_contra fun hxr => ?_⟩
  obtain ⟨o, p, hface, hone, hone'⟩ := hf
  obtain ⟨A, d, rfl⟩ :=
    exists_axisStep_eq (adjacent_of_boundary_ne_zero (right_ne_zero_of_mul hr))
  obtain ⟨o₀, hd, hpA, ho₀⟩ := exists_face_of_boundary_ne_zero (right_ne_zero_of_mul hr)
  have hpl : (sq r).plane = p := by rw [hface, Lattice.plane_octantFace]
  rw [hpl] at hpA ho₀
  have hp : p ≠ A := hpA
  obtain rfl : o.side A = d :=
    (side_eq_of_octantFace_eq hp.symm (hface.symm.trans ho₀)).trans hd
  have hxb : (sq x).boundary v (axisStep v A (o.side A)) ≠ 0 :=
    right_ne_zero_of_mul (hx.trans_ne hr)
  obtain ⟨a, haside, hp', ha⟩ := exists_face_of_boundary_ne_zero hxb
  replace ha := ha.symm
  set p' := (sq x).plane
  obtain ⟨q, hq, hqp⟩ : ∃ q, q ≠ A ∧ q ≠ p := by
    cases A <;> cases p <;> first
      | exact absurd rfl hp
      | exact ⟨.xy, by decide, by decide⟩
      | exact ⟨.xz, by decide, by decide⟩
      | exact ⟨.yz, by decide, by decide⟩
  have hside : ∀ b : Lattice.Octant, ∀ s, s ≠ A → (b.flip s).side A = b.side A :=
    fun b s hs => b.side_flip_of_ne hs.symm
  have hflipflip := flip_flip_flip o hqp
  have hp'' : p' = p ∨ p' = q := by
    cases A <;> cases p <;> cases q <;> cases hh : p' <;> simp_all
  -- the other square at the edge is one of three faces
  have hthree : sq x = octantFace v o q ∨ sq x = octantFace v (o.flip q) p ∨
      sq x = octantFace v (o.flip p) q := by
    have hcomm : (o.flip p).flip q = (o.flip q).flip p := by
      rw [← hflipflip, Lattice.Octant.flip_flip]
    have hne : sq x ≠ octantFace v o p := fun hh => hxr (h.injective (hh.trans hface.symm))
    rcases eq_or_eq_of_side_eq hp hq hqp.symm o a haside with rfl | rfl | rfl | rfl <;>
      rcases hp'' with e | e <;> rw [e] at ha
    · exact absurd ha.symm hne
    · exact .inl ha.symm
    · exact absurd (ha.symm.trans (Lattice.octantFace_flip v o p)) hne
    · exact .inr (.inr ha.symm)
    · exact .inr (.inl ha.symm)
    · exact .inl (ha.symm.trans (Lattice.octantFace_flip v o q))
    · exact .inr (.inl (ha.symm.trans (by rw [hcomm, Lattice.octantFace_flip])))
    · exact .inr (.inr (ha.symm.trans (Lattice.octantFace_flip v (o.flip p) q)))
  rcases hthree with e | e | e
  · exact not_seesOneSign_of_alike hface e .refl .refl hp hq rfl
      (corner_turn hp hq hqp.symm _) hx hone
  · by_cases hy₁ : IsExposed (Set.range sq) v o q
    · by_cases hy₂ : IsExposed (Set.range sq) v (o.flip q) q ∧
          IsExposed (Set.range sq) v (o.flip p) q
      · -- four squares at the edge
        obtain ⟨y₁, h₁⟩ := hy₁
        obtain ⟨y₂, h₂⟩ := hy₂.2
        set w := axisStep v A (o.side A)
        have hne : ∀ {y : ι} {b : Lattice.Octant}, sq y = octantFace v b q →
            b.side A = o.side A → edgeSign sq τ y v w ≠ 0 := fun {y b} hy hb =>
          mul_ne_zero (Units.ne_zero _) (by
            rw [hy, show w = axisStep v A (b.side A) by rw [hb]]
            rcases boundary_octantFace_units (v := v) hq b with k | k <;> rw [k] <;> norm_num)
        have n₁ := hne h₁ rfl
        have n₂ := hne h₂ (hside o p hp)
        have hplane : ∀ {y : ι} {b : Lattice.Octant} {s : Plane}, sq y = octantFace v b s →
            (sq y).plane = s := fun {y b s} hy => by rw [hy, Lattice.plane_octantFace]
        have d₁ : y₁ ≠ r := fun hh => hqp ((hplane h₁).symm.trans (hh ▸ hplane hface))
        have d₂ : y₂ ≠ r := fun hh => hqp ((hplane h₂).symm.trans (hh ▸ hplane hface))
        have d₁' : y₁ ≠ x := fun hh => hqp ((hplane h₁).symm.trans (hh ▸ hplane e))
        have d₂' : y₂ ≠ x := fun hh => hqp ((hplane h₂).symm.trans (hh ▸ hplane e))
        have d₁₂ : y₂ ≠ y₁ := fun hh =>
          octantFace_flip_ne v o hqp.symm (by rw [← h₂, ← h₁, hh])
        obtain ⟨s, s', -, -, -, hall⟩ := h.edges v w r
          (curveChain_eq_zero_of_notMem h.curve (.inl hv)) hr
        classical
        obtain ⟨z₀, hle⟩ : ∃ z₀, ∀ z, edgeSign sq τ z v w ≠ 0 → z ∈ ({s, s', z₀} : Finset ι) := by
          by_cases hz : ∃ z, edgeSign sq τ z v w ≠ 0 ∧ z ≠ s ∧ z ≠ s'
          · obtain ⟨z₀, hz₀, hs, hs'⟩ := hz
            exact ⟨z₀, fun z hz => by simpa using (hall z₀ hz₀ hs hs').2 z hz⟩
          · push Not at hz
            refine ⟨s, fun z hz' => ?_⟩
            rcases eq_or_ne z s with rfl | hzs
            · simp
            · simp [hz z hz' hzs]
        have hsub : ({r, x, y₁, y₂} : Finset ι) ⊆ {s, s', z₀} := by
          simp only [insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨hle r hr, hle x (hx.trans_ne hr), hle y₁ n₁, hle y₂ n₂⟩
        have hfour : ({r, x, y₁, y₂} : Finset ι).card = 4 := by
          simp [d₁.symm, d₂.symm, d₁'.symm, d₂'.symm, d₁₂.symm, Ne.symm hxr]
        have := (card_le_card hsub).trans card_le_three
        omega
      · rw [Lattice.isExposed_flip_iff] at hy₂
        have hn : ¬IsExposed (Set.range sq) v (o.flip p) q := fun hh => hy₂ ⟨hy₁, hh⟩
        refine not_seesOneSign_of_alike (t₁ := r) (t₂ := x) (o₁ := o.flip p)
          (o₂ := (o.flip p).flip q) (p₁ := p) (p₂ := p) (by rw [Lattice.octantFace_flip, hface]) ?_ .refl (SameSector.flip hn) hp hp
          (hside _ q hq) (flip_turn _ _ _ _) (by rw [hside o p hp]; exact hx) hone'
        rw [e, ← Lattice.octantFace_flip v ((o.flip p).flip q) p, ← hflipflip]
        simp only [Lattice.Octant.flip_flip]
    · exact not_seesOneSign_of_alike hface e .refl (SameSector.flip hy₁) hp hp (hside o q hq)
        (flip_turn _ _ _ _) hx hone
  · exact not_seesOneSign_of_alike (o₁ := o.flip p) (o₂ := o.flip p) (p₁ := p)
      (by rw [Lattice.octantFace_flip, hface]) e .refl .refl hp hq rfl
      (corner_turn hp hq hqp.symm _) (by rw [hside o p hp]; exact hx) hone'

/-- An edge of the square off the curve with just one other square. -/
def IsInteriorSide (S : Finset Vertex) (next : Equiv.Perm Vertex) (sq : ι → Square)
    (τ : ι → ℤˣ) (r : ι) (u v : Vertex) : Prop :=
  curveChain S next u v = 0 ∧ edgeSign sq τ r u v ≠ 0 ∧
    ∃ r', r' ≠ r ∧ edgeSign sq τ r' u v ≠ 0 ∧ ∀ x, edgeSign sq τ x u v ≠ 0 → x = r ∨ x = r'

omit [Fintype ι] in
/-- Interior sides do not depend on the direction. -/
theorem IsInteriorSide.comm {r : ι} {u v : Vertex} (h : IsInteriorSide S next sq τ r u v) :
    IsInteriorSide S next sq τ r v u := by
  obtain ⟨hc, hr, r', hne, hr', hall⟩ := h
  simp only [IsInteriorSide, edgeSign_swap _ u v, ne_eq, neg_eq_zero, curveChain_swap S next u v]
  exact ⟨hc, hr, r', hne, hr', hall⟩

open Classical in
/-- The interior edges of a square. -/
noncomputable def interiorSides (S : Finset Vertex) (next : Equiv.Perm Vertex) (sq : ι → Square)
    (τ : ι → ℤˣ) (r : ι) : Finset (Sym2 Vertex) :=
  ((squareVertices (sq r) ×ˢ squareVertices (sq r)).filter fun p =>
    IsInteriorSide S next sq τ r p.1 p.2).image fun p => s(p.1, p.2)

omit [Fintype ι] in
/-- The interior edges are the interior sides. -/
theorem mk_mem_interiorSides {r : ι} {u v : Vertex} :
    s(u, v) ∈ interiorSides S next sq τ r ↔ IsInteriorSide S next sq τ r u v := by
  classical
  simp only [interiorSides, mem_image, mem_filter, mem_product, Prod.exists]
  refine ⟨?_, fun h => ⟨u, v, ⟨⟨?_, ?_⟩, h⟩, rfl⟩⟩
  · rintro ⟨a, b, ⟨-, h⟩, e⟩
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h, h.comm]
  · exact mem_squareVertices_of_boundary_ne_zero (right_ne_zero_of_mul h.2.1)
  · exact mem_squareVertices_of_boundary_ne_zero (right_ne_zero_of_mul h.comm.2.1)

open Classical in
/-- **Bits on interior edges with given parities**, if these are even on every piece. -/
theorem exists_sideBits (n : ι → ZMod 2)
    (hn : ∀ r, ∑ r' ∈ univ.filter (ReflTransGen (IsPieceStep S next sq τ) r), n r' = 0) :
    ∃ b : Sym2 Vertex → ZMod 2, ∀ r, ∑ e ∈ interiorSides S next sq τ r, b e = n r := by
  let R : ι ⊕ Sym2 Vertex → ι ⊕ Sym2 Vertex → Prop := fun x y => match x, y with
    | .inl r, .inr e => e ∈ interiorSides S next sq τ r
    | .inr e, .inl r => e ∈ interiorSides S next sq τ r
    | _, _ => False
  set E := univ.biUnion fun r => interiorSides S next sq τ r
  set V : Finset (ι ⊕ Sym2 Vertex) := univ.image Sum.inl ∪ E.image Sum.inr
  have hsymm : ∀ x y, R x y → R y x := fun x y => by cases x <;> cases y <;> exact id
  have hmem : ∀ x y, R x y → y ∈ V := fun x y h => by
    cases x <;> cases y <;> try exact h.elim
    · exact mem_union_right _ (mem_image_of_mem _ (mem_biUnion.2 ⟨_, mem_univ _, h⟩))
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  -- an interior edge has two squares
  have htwo : ∀ {e r}, e ∈ interiorSides S next sq τ r → ∃ r', r' ≠ r ∧
      e ∈ interiorSides S next sq τ r' ∧ IsPieceStep S next sq τ r r' ∧
      ∀ x, e ∈ interiorSides S next sq τ x → x = r ∨ x = r' := by
    intro e r he
    induction e using Sym2.ind with
    | h u v =>
      obtain ⟨hc, hr, r', hne, hr', hall⟩ := mk_mem_interiorSides.1 he
      exact ⟨r', hne, mk_mem_interiorSides.2 ⟨hc, hr', r, hne.symm, hr,
          fun x hx => (hall x hx).symm⟩, ⟨u, v, hc, hr, hr', hall⟩,
        fun x hx => hall x (mk_mem_interiorSides.1 hx).2.1⟩
  have hpiece : ∀ r x, ReflTransGen R (.inl r) x → match x with
      | .inl r' => ReflTransGen (IsPieceStep S next sq τ) r r'
      | .inr e => ∃ r', ReflTransGen (IsPieceStep S next sq τ) r r' ∧
          e ∈ interiorSides S next sq τ r' := by
    intro r x hx
    induction hx with
    | refl => exact .refl
    | @tail y z _ hyz ih =>
      cases y <;> cases z <;> try exact hyz.elim
      · exact ⟨_, ih, hyz⟩
      · obtain ⟨r', hr', he⟩ := ih
        obtain ⟨r'', -, -, hstep, hall⟩ := htwo he
        rcases hall _ hyz with rfl | rfl
        exacts [hr', hr'.tail hstep]
  have hinpiece : ∀ r r', ReflTransGen R (.inl r) (.inl r') →
      ReflTransGen (IsPieceStep S next sq τ) r r' := fun r r' h => hpiece r _ h
  have hjoin : ∀ {r r'}, ReflTransGen (IsPieceStep S next sq τ) r r' →
      ReflTransGen R (.inl r) (.inl r') := by
    intro r r' hrr
    induction hrr with
    | refl => exact .refl
    | @tail a c _ hac ih =>
      obtain ⟨u, v, hc, ha, hcv, hall⟩ := hac
      rcases eq_or_ne a c with rfl | hne
      · exact ih
      · exact (ih.tail (c := .inr s(u, v))
          (mk_mem_interiorSides.2 ⟨hc, ha, c, hne.symm, hcv, hall⟩)).tail
          (mk_mem_interiorSides.2 ⟨hc, hcv, a, hne, ha, fun x hx => (hall x hx).symm⟩)
  let t : ι ⊕ Sym2 Vertex → ZMod 2 := Sum.elim n fun _ => 0
  obtain ⟨f, hf, hR, hsum⟩ := exists_join hsymm
    (fun x h => by cases x <;> exact h) hmem t fun x hx => by
      obtain ⟨r, hxr⟩ : ∃ r, ReflTransGen R x (.inl r) := by
        rcases x with r | e
        · exact ⟨r, .refl⟩
        · rcases mem_union.1 hx with h | h
          · simp at h
          · obtain ⟨e', he', heq⟩ := mem_image.1 h
            obtain rfl := Sum.inr.inj heq
            obtain ⟨r, -, hr⟩ := mem_biUnion.1 he'
            exact ⟨r, .single hr⟩
      have hrx : ReflTransGen R (.inl r) x :=
        ReflTransGen.mono (fun a b hab => hsymm b a hab) _ _ hxr.swap
      rw [← sum_subset (s₁ := (univ.filter
          (ReflTransGen (IsPieceStep S next sq τ) r)).image Sum.inl) ?_ ?_,
        sum_image fun _ _ _ _ h => Sum.inl.inj h]
      · exact hn r
      · intro y hy
        obtain ⟨r', hr', rfl⟩ := mem_image.1 hy
        exact mem_filter.2 ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ _)),
          hxr.trans (hjoin (mem_filter.1 hr').2)⟩
      · intro y hy hny
        rcases y with r' | e
        · exact absurd (mem_image_of_mem _ (mem_filter.2
            ⟨mem_univ r', hinpiece r r' (hrx.trans (mem_filter.1 hy).2)⟩)) hny
        · rfl
  have hinl : ∀ r, (Sum.inl r : ι ⊕ Sym2 Vertex) ∈ V := fun r =>
    mem_union_left _ (mem_image_of_mem _ (mem_univ r))
  -- the two squares of an edge get the same bit
  have hsame : ∀ {e r r'}, e ∈ interiorSides S next sq τ r → e ∈ interiorSides S next sq τ r' →
      f (.inl r) (.inr e) = f (.inl r') (.inr e) := by
    intro e r r' he he'
    rcases eq_or_ne r r' with rfl | hne
    · rfl
    obtain ⟨r₁, -, -, -, hall⟩ := htwo he
    obtain rfl : r' = r₁ := (hall r' he').resolve_left hne.symm
    have h0 := hsum (.inr e) (mem_union_right _ (mem_image_of_mem _ (mem_biUnion.2
      ⟨r, mem_univ _, he⟩)))
    rw [← sum_subset (s₁ := {.inl r, .inl r'}) (by simp [insert_subset_iff, hinl]) ?_,
      sum_pair (by simpa using hne)] at h0
    · rw [hf _ (.inr e), hf (.inl r') (.inr e)]
      exact CharTwo.add_eq_zero.1 h0
    · intro y _ hny
      by_contra hy
      have := hR _ _ hy
      rcases y with x | e'
      · rcases hall x this with rfl | rfl <;> simp at hny
      · exact this
  refine ⟨fun e => if hex : ∃ r, e ∈ interiorSides S next sq τ r then
    f (.inl hex.choose) (.inr e) else 0, fun r => ?_⟩
  refine Eq.trans ?_ (hsum (.inl r) (hinl r))
  rw [← sum_subset (s₁ := (interiorSides S next sq τ r).image Sum.inr) ?_ ?_,
    sum_image fun _ _ _ _ h => Sum.inr.inj h]
  · refine sum_congr rfl fun e he => ?_
    have hex : ∃ r, e ∈ interiorSides S next sq τ r := ⟨r, he⟩
    simp only [dif_pos hex]
    exact hsame hex.choose_spec he
  · exact image_subset_iff.2 fun e he =>
      mem_union_right _ (mem_image_of_mem _ (mem_biUnion.2 ⟨r, mem_univ _, he⟩))
  · intro y _ hny
    by_contra hy
    have := hR _ _ hy
    rcases y with x | e
    · exact this
    · exact hny (mem_image_of_mem _ this)

open Classical in
/-- **Bits for even pieces.**  If the chosen owners in every piece own evenly many vertices, bits
on the interior edges give every square as many, modulo `2`, as it owns vertices. -/
theorem exists_tongueShares (own : Vertex → Option ι) {W : Finset Vertex}
    (heven : ∀ t, Even (W.filter fun v =>
      ∃ r, own v = some r ∧ ReflTransGen (IsPieceStep S next sq τ) t r).card) :
    ∃ b : Sym2 Vertex → ZMod 2, ∀ r, ((W.filter fun v => own v = some r).card : ZMod 2) +
      ∑ e ∈ interiorSides S next sq τ r, b e = 0 := by
  obtain ⟨b, hb⟩ := exists_sideBits (S := S) (next := next) (sq := sq) (τ := τ)
    (fun r => ((W.filter fun v => own v = some r).card : ZMod 2)) fun r => by
      rw [← Nat.cast_sum, ← card_biUnion]
      · refine (ZMod.natCast_eq_zero_iff_even).2 ?_
        refine Eq.subst (motive := fun s => Even (Finset.card s)) ?_ (heven r)
        ext v
        simp only [mem_filter, mem_biUnion, mem_univ, true_and]
        exact ⟨fun ⟨hv, r', hr', hp⟩ => ⟨r', hp, hv, hr'⟩,
          fun ⟨r', hp, hv, hr'⟩ => ⟨hv, r', hr', hp⟩⟩
      · intro x _ y _ hxy
        exact disjoint_left.2 fun v hx hy => hxy (Option.some.inj
          ((mem_filter.1 hx).2.symm.trans (mem_filter.1 hy).2))
  exact ⟨b, fun r => by rw [hb r]; exact CharTwo.add_self_eq_zero _⟩

end FloerLinks.Detection
