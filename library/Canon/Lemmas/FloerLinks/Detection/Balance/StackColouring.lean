/-
Lemmas only: squares separating three ordered colours of cubes round a vertex.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.Bump
import Canon.Lemmas.FloerLinks.Detection.Balance.Pieces

/-!
# Three ordered colours

Where a sheet lands on a lower one the squares separate three regions.  In the order in which
every negative side is the smaller colour the middle colour is the corner that sees both signs and
the two outer colours are the two sectors that see one sign
(`FloerLinks.Detection.IsStackAt`).  A square is in one of three parts, named by the colour that
it does not touch; part `1` is the side from which tongues pass onto both others.

For colours with the properties of `FloerLinks.Detection.IsStackColouring` the sheets at the
vertex are acute, one part has the free squares, and round each edge, where the four colours in
cyclic order decide everything, lie two squares of one part or one square of each.
-/

open Grid.Cubical Relation

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace SameSector IsExposed IsAcuteAt)

/-- A face is between two colours. -/
def IsShown (col : Lattice.Octant → Fin 3) (b : Lattice.Octant × Plane) : Prop :=
  col b.1 ≠ col (b.1.flip b.2)

instance (col : Lattice.Octant → Fin 3) (b : Lattice.Octant × Plane) :
    Decidable (IsShown col b) :=
  inferInstanceAs (Decidable (_ ≠ _))

/-- The colour away from a face between two colours. -/
def viewPart (col : Lattice.Octant → Fin 3) (b : Lattice.Octant × Plane) : Fin 3 :=
  -(col b.1 + col (b.1.flip b.2))

/-- A step between neighbouring octants of one colour. -/
def ColourStep (col : Lattice.Octant → Fin 3) (o o' : Lattice.Octant) : Prop :=
  ∃ p, o' = o.flip p ∧ col o' = col o

/-- A step between faces of one part with an edge in common. -/
def PartStep (col : Lattice.Octant → Fin 3) (a b : Lattice.Octant × Plane) : Prop :=
  IsShown col a ∧ IsShown col b ∧ viewPart col a = viewPart col b ∧
    ∃ r, r ≠ a.2 ∧ r ≠ b.2 ∧ a.1.side r = b.1.side r

/-- The colour is not met both from a smaller and from a greater one. -/
def IsPlainColour (col : Lattice.Octant → Fin 3) (c : Fin 3) : Prop :=
  (∀ b : Lattice.Octant × Plane, col b.1 = c → ¬ col (b.1.flip b.2) < c) ∨
    ∀ b : Lattice.Octant × Plane, col b.1 = c → ¬ c < col (b.1.flip b.2)

/-- The colours at a vertex as at a sheet landing on another. -/
structure IsStackColouring (col : Lattice.Octant → Fin 3) : Prop where
  /-- Every colour is one sector. -/
  connected : ∀ o o', col o = col o' → ReflTransGen (ColourStep col) o o'
  /-- A colour is shown from one side of each axis. -/
  acute : ∀ o o' p, col o = col o' → IsShown col (o, p) → IsShown col (o', p) →
    o.side p = o'.side p
  /-- No edge has four changes of colour. -/
  unpinched : ∀ o f g, f ≠ g → col o ≠ col (o.flip f) → col (o.flip f) ≠ col ((o.flip f).flip g) →
    col ((o.flip f).flip g) ≠ col (o.flip g) → col (o.flip g) = col o
  /-- The plain colours are those of one face. -/
  plain : ∀ b, IsShown col b → ∃ a, IsShown col a ∧
    ∀ o, IsPlainColour col (col o) ↔ col o = col a.1 ∨ col o = col (a.1.flip a.2)
  /-- The faces of one part are one chain. -/
  linked : ∀ a b, IsShown col a → IsShown col b → viewPart col a = viewPart col b →
    ReflTransGen (PartStep col) a b

/-- The squares at `v` separate the colours of the octants, the smaller colour on the negative
side, at the level `lv` of the part. -/
def IsStackAt (X : Finset Square) (τ : Square → ℤˣ) (lev : Square → ℕ) (lv : Fin 3 → ℕ)
    (v : Vertex) (col : Lattice.Octant → Fin 3) : Prop :=
  ∀ o p, (octantFace v o p ∈ X ↔ IsShown col (o, p)) ∧
    (octantFace v o p ∈ X →
      (o.side p == (octantFace v o p).negSide (τ (octantFace v o p))) =
          decide (col o < col (o.flip p)) ∧
        lev (octantFace v o p) = lv (viewPart col (o, p)))

/-- The part of the free squares at a vertex: that of the plain colours. -/
def IsFreePart (col : Lattice.Octant → Fin 3) (P : Fin 3) : Prop :=
  ∃ b, IsShown col b ∧ IsPlainColour col (col b.1) ∧ IsPlainColour col (col (b.1.flip b.2)) ∧
    viewPart col b = P

/-- A face is named from its two octants only. -/
theorem octantFace_eq_iff {v : Vertex} {o o' : Lattice.Octant} {p p' : Plane} :
    octantFace v o p = octantFace v o' p' ↔ p = p' ∧ (o' = o ∨ o' = o.flip p) := by
  obtain ⟨x, y, z⟩ := v
  obtain ⟨i, j, k⟩ := o
  obtain ⟨i', j', k'⟩ := o'
  cases p <;> cases p' <;>
    cases i <;> cases j <;> cases k <;> cases i' <;> cases j' <;> cases k' <;>
    simp [octantFace, Lattice.Octant.flip] <;> omega

/-- The part of a face is that from the other side. -/
theorem viewPart_flip (col : Lattice.Octant → Fin 3) (o : Lattice.Octant) (p : Plane) :
    viewPart col (o.flip p, p) = viewPart col (o, p) := by
  simp [viewPart, add_comm]

/-- The part of a face does not depend on the view. -/
theorem viewPart_eq_of_face_eq {col : Lattice.Octant → Fin 3} {v : Vertex}
    {o o' : Lattice.Octant} {p p' : Plane} (e : octantFace v o p = octantFace v o' p') :
    viewPart col (o, p) = viewPart col (o', p') := by
  obtain ⟨rfl, rfl | rfl⟩ := octantFace_eq_iff.1 e
  exacts [rfl, (viewPart_flip col o p).symm]

variable {X : Finset Square} {τ : Square → ℤˣ} {lev : Square → ℕ} {lv : Fin 3 → ℕ} {v : Vertex}
  {col : Lattice.Octant → Fin 3}

/-- A sector has one colour. -/
theorem IsStackAt.colour_eq (h : IsStackAt X τ lev lv v col) {o o' : Lattice.Octant}
    (hs : SameSector (Set.range (Subtype.val : X → Square)) v o o') : col o = col o' := by
  induction hs with
  | refl => rfl
  | @tail a b _ hab ih =>
    obtain ⟨p, hp, rfl⟩ := hab
    rw [ih]
    by_contra hne
    exact hp (mem_range_val.2 ((h a p).1.2 hne))

/-- A colour is one sector. -/
theorem IsStackAt.sameSector (h : IsStackAt X τ lev lv v col) (hcol : IsStackColouring col)
    {o o' : Lattice.Octant} (he : col o = col o') :
    SameSector (Set.range (Subtype.val : X → Square)) v o o' :=
  ReflTransGen.mono (fun a b ⟨p, e, hc⟩ =>
    ⟨p, fun hp => (h a p).1.1 (mem_range_val.1 hp) (by rw [← e]; exact hc.symm), e⟩) _ _
    (hcol.connected o o' he)

/-- **The sheets at a stack of colours are acute.** -/
theorem IsStackAt.isAcuteAt (h : IsStackAt X τ lev lv v col) (hcol : IsStackColouring col) :
    IsAcuteAt (Set.range (Subtype.val : X → Square)) v := fun o o' p hs he he' =>
  hcol.acute o o' p (h.colour_eq hs) ((h o p).1.1 (mem_range_val.1 he))
    ((h o' p).1.1 (mem_range_val.1 he'))

/-- **The sectors that see one sign** are those of the plain colours. -/
theorem IsStackAt.seesOneSign_iff (h : IsStackAt X τ lev lv v col) (hcol : IsStackColouring col)
    (o : Lattice.Octant) :
    SeesOneSign (Subtype.val : X → Square) (fun t => τ t.1) v o ↔ IsPlainColour col (col o) := by
  constructor
  · rintro ⟨b, hb⟩
    by_contra hn
    simp only [IsPlainColour, not_or, not_forall, not_not, exists_prop] at hn
    obtain ⟨⟨⟨a, p⟩, ha, hlt⟩, ⟨a', p'⟩, ha', hlt'⟩ := hn
    simp only at ha ha' hlt hlt'
    have hX := (h a p).1.2 (show col a ≠ _ by rw [ha]; exact hlt.ne')
    have hX' := (h a' p').1.2 (show col a' ≠ _ by rw [ha']; exact hlt'.ne)
    have h₁ := hb a p ⟨_, hX⟩ (h.sameSector hcol ha.symm) rfl
    have h₂ := hb a' p' ⟨_, hX'⟩ (h.sameSector hcol ha'.symm) rfl
    simp only [((h a p).2 hX).1, decide_eq_false (ha ▸ hlt.asymm)] at h₁
    simp only [((h a' p').2 hX').1, decide_eq_true (ha' ▸ hlt')] at h₂
    exact Bool.false_ne_true (h₁.trans h₂.symm)
  · intro hp
    have key : ∀ (a : Lattice.Octant) (p : Plane) (t : X),
        SameSector (Set.range (Subtype.val : X → Square)) v o a → t.1 = octantFace v a p →
          col a = col o ∧ col a ≠ col (a.flip p) ∧
            (a.side p == t.1.negSide (τ t.1)) = decide (col a < col (a.flip p)) := by
      intro a p t hs e
      rw [e]
      exact ⟨(h.colour_eq hs).symm, (h a p).1.1 (e ▸ t.2), ((h a p).2 (e ▸ t.2)).1⟩
    rcases hp with hp | hp
    · refine ⟨true, fun a p t hs e => ?_⟩
      obtain ⟨hc, hne, hside⟩ := key a p t hs e
      rw [hside, decide_eq_true_iff]
      exact lt_of_le_of_ne (not_lt.1 (hc ▸ hp (a, p) hc)) hne
    · refine ⟨false, fun a p t hs e => ?_⟩
      obtain ⟨hc, -, hside⟩ := key a p t hs e
      rw [hside, decide_eq_false_iff_not]
      exact hc ▸ hp (a, p) hc

/-- A square at `v` is shown. -/
theorem IsStackAt.exists_view (h : IsStackAt X τ lev lv v col) {t : X}
    (hv : v ∈ squareVertices t.1) :
    ∃ b : Lattice.Octant × Plane, IsShown col b ∧ t.1 = octantFace v b.1 b.2 := by
  obtain ⟨o, hface, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 hv) true
  exact ⟨(o, t.1.plane), (h o _).1.1 (by rw [hface]; exact t.2), hface.symm⟩

/-- **Every vertex of the squares has a sole free one, of the free part.** -/
theorem IsStackAt.exists_isSoleFreeAt (h : IsStackAt X τ lev lv v col)
    (hcol : IsStackColouring col) {t : X} (hv : v ∈ squareVertices t.1) :
    ∃ (r : X) (b : Lattice.Octant × Plane), r.1 = octantFace v b.1 b.2 ∧
      IsFreePart col (viewPart col b) ∧
      IsSoleFreeAt (Subtype.val : X → Square) (fun t => τ t.1) r v := by
  obtain ⟨a, hsa, -⟩ := h.exists_view hv
  obtain ⟨b, hsb, hplain⟩ := hcol.plain a hsa
  have h₁ := (hplain b.1).2 (.inl rfl)
  have h₂ := (hplain (b.1.flip b.2)).2 (.inr rfl)
  refine ⟨⟨_, (h b.1 b.2).1.2 hsb⟩, b, rfl, ⟨b, hsb, h₁, h₂, rfl⟩, b.1, b.2, rfl,
    (h.seesOneSign_iff hcol _).2 h₁, (h.seesOneSign_iff hcol _).2 h₂, fun o' ho' => ?_⟩
  exact ((hplain o').1 ((h.seesOneSign_iff hcol o').1 ho')).imp (h.sameSector hcol)
    (h.sameSector hcol)

/-- There is one free part. -/
theorem IsStackColouring.freePart_unique (hcol : IsStackColouring col) {P Q : Fin 3}
    (hP : IsFreePart col P) (hQ : IsFreePart col Q) : P = Q := by
  obtain ⟨a, hsa, ha₁, ha₂, rfl⟩ := hP
  obtain ⟨b, hsb, hb₁, hb₂, rfl⟩ := hQ
  obtain ⟨c, -, hplain⟩ := hcol.plain a hsa
  have key : ∀ {x y c d : Fin 3}, x ≠ y → (x = c ∨ x = d) → (y = c ∨ y = d) → x + y = c + d := by
    rintro x y c d hne (rfl | rfl) (rfl | rfl) <;>
      first | exact absurd rfl hne | rfl | exact add_comm _ _
  simp only [viewPart, key hsa ((hplain _).1 ha₁) ((hplain _).1 ha₂),
    key hsb ((hplain _).1 hb₁) ((hplain _).1 hb₂)]

/-- **Free squares are of the free part.** -/
theorem IsStackAt.part_of_isFreeAt (h : IsStackAt X τ lev lv v col) (hcol : IsStackColouring col)
    {r : X} (hr : IsFreeAt (Subtype.val : X → Square) (fun t => τ t.1) r v) :
    ∃ b : Lattice.Octant × Plane, r.1 = octantFace v b.1 b.2 ∧
      IsFreePart col (viewPart col b) := by
  obtain ⟨o, p, hface, h₁, h₂⟩ := hr
  exact ⟨(o, p), hface, (o, p), (h o p).1.1 (hface ▸ r.2), (h.seesOneSign_iff hcol o).1 h₁,
    (h.seesOneSign_iff hcol _).1 h₂, rfl⟩

/-- The sign of a face at an edge. -/
theorem IsStackAt.edgeSign_face (h : IsStackAt X τ lev lv v col) {o : Lattice.Octant}
    {p r : Plane} (hp : p ≠ r) {s : X} (hs : s.1 = octantFace v o p) :
    edgeSign Subtype.val (fun t => τ t.1) s v (axisStep v r (o.side r)) =
      (if col o < col (o.flip p) then -1 else 1) * (octantOrientation o * planeTurn r p) := by
  have h₁ := side_beq_negSide (sq := (Subtype.val : X → Square)) (τ := fun t => τ t.1)
    (r := r) hp hs
  simp only [hs, ((h o p).2 (hs ▸ s.2)).1] at h₁
  have hu : edgeSign Subtype.val (fun t => τ t.1) s v (axisStep v r (o.side r)) = 1 ∨
      edgeSign Subtype.val (fun t => τ t.1) s v (axisStep v r (o.side r)) = -1 := by
    simp only [edgeSign, hs]
    rcases Int.units_eq_one_or (τ (octantFace v o p)) with e' | e' <;>
      rcases boundary_octantFace_units (v := v) hp o with e'' | e'' <;> simp [e', e'']
  have hc : octantOrientation o * planeTurn r p = 1 ∨ octantOrientation o * planeTurn r p = -1 := by
    obtain ⟨x, y, z⟩ := o
    revert hp
    cases r <;> cases p <;> cases x <;> cases y <;> cases z <;> decide +kernel
  rw [decide_eq_decide, mul_assoc] at h₁
  simp only [h₁]
  rcases hu with e' | e' <;> rcases hc with e'' | e'' <;> simp [e', e'']

/-- The part of the change from `k i` to `k (i + 1)` in a cycle of four colours. -/
def cyclePart (k : Fin 4 → Fin 3) (i : Fin 4) : Fin 3 := -(k i + k (i + 1))

/-- The sign of that change. -/
def cycleSign (k : Fin 4 → Fin 3) (i : Fin 4) : ℤ := if k i < k (i + 1) then -1 else 1

/-- The squares at an edge read as the changes in the cycle of its four colours. -/
structure EdgeCycle (X : Finset Square) (τ : Square → ℤˣ) (lev : Square → ℕ) (lv : Fin 3 → ℕ)
    (v w : Vertex) (col : Lattice.Octant → Fin 3) (k : Fin 4 → Fin 3) (φ : Fin 4 → Square) :
    Prop where
  /-- The four faces are different. -/
  inj : Function.Injective φ
  /-- Some colour stays. -/
  stays : ∃ i, k i = k (i + 1)
  /-- A face is a square just when the colour changes. -/
  mem : ∀ i, φ i ∈ X ↔ k i ≠ k (i + 1)
  /-- Every square at the edge is one of the faces. -/
  cover : ∀ t : X, (t.1).boundary v w ≠ 0 → ∃ i, t.1 = φ i
  /-- The level and the part of a face. -/
  part : ∀ i, (φ i ∈ X → lev (φ i) = lv (cyclePart k i)) ∧
    ∀ o p, octantFace v o p = φ i → viewPart col (o, p) = cyclePart k i
  /-- The signs follow the cycle. -/
  sign : ∃ K : ℤ, K ≠ 0 ∧ ∀ i (t : X), t.1 = φ i →
    edgeSign Subtype.val (fun t => τ t.1) t v w = cycleSign k i * K

/-- **Every edge at the vertex has its cycle.** -/
theorem IsStackAt.exists_edgeCycle (h : IsStackAt X τ lev lv v col) (hcol : IsStackColouring col)
    {w : Vertex} (hw : Adjacent v w) : ∃ k φ, EdgeCycle X τ lev lv v w col k φ := by
  obtain ⟨r, ε, rfl⟩ := exists_axisStep_eq hw
  obtain ⟨f, g, hf, hg, hfg⟩ : ∃ f g : Plane, f ≠ r ∧ g ≠ r ∧ f ≠ g := by
    cases r
    exacts [⟨.xz, .yz, by decide, by decide, by decide⟩,
      ⟨.xy, .yz, by decide, by decide, by decide⟩, ⟨.xy, .xz, by decide, by decide, by decide⟩]
  obtain ⟨o, rfl⟩ : ∃ o : Lattice.Octant, o.side r = ε := ⟨(ε, ε, ε), by cases r <;> rfl⟩
  set a : Fin 4 → Lattice.Octant := ![o, o.flip f, (o.flip f).flip g, o.flip g]
  set q : Fin 4 → Plane := ![f, g, f, g]
  have hcomm : (o.flip f).flip g = (o.flip g).flip f := by
    obtain ⟨x, y, z⟩ := o
    cases f <;> cases g <;> simp [Lattice.Octant.flip]
  have hstep : ∀ i, (a i).flip (q i) = a (i + 1) := by
    intro i
    fin_cases i
    · rfl
    · rfl
    · show ((o.flip f).flip g).flip f = o.flip g
      rw [hcomm, Lattice.Octant.flip_flip]
    · show (o.flip g).flip g = o
      rw [Lattice.Octant.flip_flip]
  have hside : ∀ i, (a i).side r = o.side r := by
    intro i
    fin_cases i <;> simp [a, Lattice.Octant.side_flip_of_ne, Ne.symm hf, Ne.symm hg]
  have hq : ∀ i, q i ≠ r := fun i => by fin_cases i <;> assumption
  refine ⟨fun i => col (a i), fun i => octantFace v (a i) (q i), fun i j e => ?_, ?_,
    fun i => ?_, fun t ht => ?_, fun i => ⟨fun hX => ?_, fun o' p' e => ?_⟩, ?_⟩
  · obtain ⟨e₁, e₂⟩ := octantFace_eq_iff.1 e
    rw [hstep] at e₂
    revert e₁ e₂
    obtain ⟨x, y, z⟩ := o
    fin_cases i <;> fin_cases j <;> cases f <;> cases g <;> cases x <;> cases y <;> cases z <;>
      first | exact absurd rfl hfg | simp [a, q, Lattice.Octant.flip]
  · by_contra hn
    push Not at hn
    exact (hn 3) (hcol.unpinched o f g hfg (hn 0) (hn 1) (hn 2))
  · simp only [← hstep]
    exact (h (a i) (q i)).1
  · obtain ⟨o', ho', hp, hface⟩ := exists_face_of_boundary_ne_zero ht
    have hplane : t.1.plane = f ∨ t.1.plane = g := by
      revert hp hf hg hfg
      cases t.1.plane <;> cases r <;> cases f <;> cases g <;> decide
    obtain ⟨i, rfl⟩ : ∃ i, o' = a i := by
      rcases eq_or_eq_of_side_eq hf hg hfg o o' ho' with e | e | e | e
      exacts [⟨0, e⟩, ⟨1, e⟩, ⟨3, e⟩, ⟨2, e⟩]
    -- the face is seen from one of the octants of its change
    obtain ⟨j, hj, e⟩ : ∃ j, q j = t.1.plane ∧ (a i = a j ∨ a i = a (j + 1)) := by
      rcases hplane with e | e <;> rw [e] <;> fin_cases i
      exacts [⟨0, rfl, .inl rfl⟩, ⟨0, rfl, .inr rfl⟩, ⟨2, rfl, .inl rfl⟩, ⟨2, rfl, .inr rfl⟩,
        ⟨3, rfl, .inr rfl⟩, ⟨1, rfl, .inl rfl⟩, ⟨1, rfl, .inr rfl⟩, ⟨3, rfl, .inl rfl⟩]
    exact ⟨j, hface.trans (octantFace_eq_iff.2 ⟨hj, e.imp id fun e' => by rw [hstep, e']⟩).symm⟩
  · rw [((h (a i) (q i)).2 hX).2]
    simp only [viewPart, cyclePart, hstep]
  · rw [viewPart_eq_of_face_eq e]
    simp only [viewPart, cyclePart, hstep]
  · refine ⟨octantOrientation o * planeTurn r f, mul_ne_zero ?_ ?_, fun i t e => ?_⟩
    · obtain ⟨x, y, z⟩ := o
      cases x <;> cases y <;> cases z <;> decide
    · cases r <;> cases f <;> decide
    rw [← hside i, h.edgeSign_face (hq i) e, hstep]
    have hturn : planeTurn r g = -planeTurn r f := by
      revert hf hg hfg
      cases r <;> cases f <;> cases g <;> decide
    simp only [cycleSign]
    fin_cases i <;> simp [a, q, octantOrientation_flip, hturn]

/-- The colour changes from `k i` to the next. -/
def IsChange (k : Fin 4 → Fin 3) (i : Fin 4) : Prop := k i ≠ k (i + 1)

instance (k : Fin 4 → Fin 3) (i : Fin 4) : Decidable (IsChange k i) :=
  inferInstanceAs (Decidable (_ ≠ _))

/-- Two changes that are the only ones, with opposite signs. -/
def IsPairChange (k : Fin 4 → Fin 3) (i j : Fin 4) : Prop :=
  cycleSign k j = -cycleSign k i ∧ ∀ e, IsChange k e → e = i ∨ e = j

instance (k : Fin 4 → Fin 3) (i j : Fin 4) : Decidable (IsPairChange k i j) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A change alone with its sign. -/
def IsLoneChange (k : Fin 4 → Fin 3) (i : Fin 4) : Prop :=
  ∀ e, IsChange k e → cycleSign k e = cycleSign k i → e = i

instance (k : Fin 4 → Fin 3) (i : Fin 4) : Decidable (IsLoneChange k i) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- Two changes for the lower squares and only one more, of the upper part `β`. -/
def IsLowerPair (k : Fin 4 → Fin 3) (β : Fin 3) (x y : Fin 4) : Prop :=
  IsChange k x ∧ IsChange k y ∧ cycleSign k y = -cycleSign k x ∧
    (cyclePart k x = cyclePart k y ∨ cyclePart k x ≠ β ∧ cyclePart k y ≠ β) ∧
    ∀ e, IsChange k e → e ≠ x → e ≠ y → cyclePart k x ≠ β ∧ cyclePart k e = β ∧
      ∀ e', IsChange k e' → e' = x ∨ e' = y ∨ e' = e

instance (k : Fin 4 → Fin 3) (β : Fin 3) (x y : Fin 4) : Decidable (IsLowerPair k β x y) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- **The facts on cycles of four colours in which a colour stays.** -/
theorem cycle_table : ∀ a b c d : Fin 3, (∃ i, ¬ IsChange ![a, b, c, d] i) →
    ∀ i, IsChange ![a, b, c, d] i →
      (∀ β : Fin 3, β ≠ 1 → ∃ x y, IsLowerPair ![a, b, c, d] β x y) ∧
      ∀ j, IsChange ![a, b, c, d] j →
        (i ≠ j → cyclePart ![a, b, c, d] i = cyclePart ![a, b, c, d] j →
          IsPairChange ![a, b, c, d] i j) ∧
        (cyclePart ![a, b, c, d] i = 1 → cyclePart ![a, b, c, d] j ≠ 1 →
          cycleSign ![a, b, c, d] j = -cycleSign ![a, b, c, d] i ∧
            IsLoneChange ![a, b, c, d] i) ∧
        (cycleSign ![a, b, c, d] j = -cycleSign ![a, b, c, d] i →
          IsLoneChange ![a, b, c, d] i →
            cyclePart ![a, b, c, d] i = cyclePart ![a, b, c, d] j ∨
              cyclePart ![a, b, c, d] i = 1) ∧
        ((∀ e, IsChange ![a, b, c, d] e → e = i ∨ e = j) →
          cyclePart ![a, b, c, d] i = cyclePart ![a, b, c, d] j) := by
  decide +kernel

variable {w : Vertex} {k : Fin 4 → Fin 3} {φ : Fin 4 → Square}

/-- A square at the edge is a face with a change of colour. -/
theorem EdgeCycle.exists_index (hk : EdgeCycle X τ lev lv v w col k φ) {t : X}
    (ht : edgeSign Subtype.val (fun t => τ t.1) t v w ≠ 0) :
    ∃ i, t.1 = φ i ∧ IsChange k i :=
  let ⟨i, hi⟩ := hk.cover t (right_ne_zero_of_mul ht)
  ⟨i, hi, (hk.mem i).1 (hi ▸ t.2)⟩

/-- The edge signs of the faces of a cycle agree just when their signs in the cycle do. -/
theorem EdgeCycle.sign_rules (hk : EdgeCycle X τ lev lv v w col k φ) {i j : Fin 4} {x y : X}
    (hx : x.1 = φ i) (hy : y.1 = φ j) :
    edgeSign Subtype.val (fun t => τ t.1) x v w ≠ 0 ∧
    (edgeSign Subtype.val (fun t => τ t.1) y v w = edgeSign Subtype.val (fun t => τ t.1) x v w ↔
      cycleSign k j = cycleSign k i) ∧
    (edgeSign Subtype.val (fun t => τ t.1) y v w = -edgeSign Subtype.val (fun t => τ t.1) x v w ↔
      cycleSign k j = -cycleSign k i) := by
  obtain ⟨K, hK, hs⟩ := hk.sign
  rw [hs i x hx, hs j y hy, ← neg_mul, mul_left_inj' hK, mul_left_inj' hK]
  exact ⟨mul_ne_zero (by unfold cycleSign; split_ifs <;> decide) hK, .rfl, .rfl⟩

/-- The table applies to the cycle of an edge. -/
theorem EdgeCycle.table (hk : EdgeCycle X τ lev lv v w col k φ) {i : Fin 4}
    (hi : IsChange k i) :
    (∀ β : Fin 3, β ≠ 1 → ∃ x y, IsLowerPair k β x y) ∧
      ∀ j, IsChange k j →
        (i ≠ j → cyclePart k i = cyclePart k j → IsPairChange k i j) ∧
        (cyclePart k i = 1 → cyclePart k j ≠ 1 →
          cycleSign k j = -cycleSign k i ∧ IsLoneChange k i) ∧
        (cycleSign k j = -cycleSign k i → IsLoneChange k i →
          cyclePart k i = cyclePart k j ∨ cyclePart k i = 1) ∧
        ((∀ e, IsChange k e → e = i ∨ e = j) → cyclePart k i = cyclePart k j) := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, k = ![a, b, c, d] :=
    ⟨k 0, k 1, k 2, k 3, funext fun j => by fin_cases j <;> rfl⟩
  obtain ⟨j, hj⟩ := hk.stays
  exact cycle_table a b c d ⟨j, not_not.2 hj⟩ i hi

/-- **The squares at an edge**: none besides two of one level with opposite signs and one more of
a higher level. -/
theorem IsStackAt.edges (h : IsStackAt X τ lev lv v col) (hcol : IsStackColouring col)
    {β : Fin 3} (hβ : β ≠ 1) (hlv : ∀ P, P ≠ β → lv P = lv 1) (hhigh : max (lv 1) 1 < lv β)
    {t : X} (ht : edgeSign Subtype.val (fun t => τ t.1) t v w ≠ 0) :
    ∃ r r' : X, lev r.1 = lev r'.1 ∧ edgeSign Subtype.val (fun t => τ t.1) r v w ≠ 0 ∧
      edgeSign Subtype.val (fun t => τ t.1) r' v w =
        -edgeSign Subtype.val (fun t => τ t.1) r v w ∧
      ∀ e : X, edgeSign Subtype.val (fun t => τ t.1) e v w ≠ 0 → e ≠ r → e ≠ r' →
        max (lev r.1) 1 < lev e.1 ∧ ∀ e' : X, edgeSign Subtype.val (fun t => τ t.1) e' v w ≠ 0 →
          e' = r ∨ e' = r' ∨ e' = e := by
  obtain ⟨k, φ, hk⟩ := h.exists_edgeCycle hcol
    (adjacent_of_boundary_ne_zero (right_ne_zero_of_mul ht))
  obtain ⟨i, -, hi⟩ := hk.exists_index ht
  obtain ⟨x, y, hx, hy, hs, hP, hrest⟩ := (hk.table hi).1 β hβ
  obtain ⟨hnx, -, hopp⟩ := hk.sign_rules (x := ⟨_, (hk.mem x).2 hx⟩) (y := ⟨_, (hk.mem y).2 hy⟩)
    rfl rfl
  refine ⟨⟨_, (hk.mem x).2 hx⟩, ⟨_, (hk.mem y).2 hy⟩, ?_, hnx, hopp.2 hs, fun e he h₁ h₂ => ?_⟩
  · rw [(hk.part x).1 ((hk.mem x).2 hx), (hk.part y).1 ((hk.mem y).2 hy)]
    rcases hP with e | ⟨e₁, e₂⟩
    exacts [by rw [e], by rw [hlv _ e₁, hlv _ e₂]]
  obtain ⟨j, ej, hj⟩ := hk.exists_index he
  obtain ⟨hxβ, hjβ, honly⟩ := hrest j hj (fun e' => h₁ (Subtype.ext (by rw [ej, e'])))
    fun e' => h₂ (Subtype.ext (by rw [ej, e']))
  refine ⟨?_, fun e' he' => ?_⟩
  · rw [(hk.part x).1 ((hk.mem x).2 hx), ej, (hk.part j).1 (ej ▸ e.2), hlv _ hxβ, hjβ]
    exact hhigh
  obtain ⟨l, el, hl⟩ := hk.exists_index he'
  rcases honly l hl with rfl | rfl | rfl
  exacts [.inl (Subtype.ext el), .inr (.inl (Subtype.ext el)),
    .inr (.inr (Subtype.ext (el.trans ej.symm)))]

variable {S : Finset Vertex} {next : Equiv.Perm Vertex} {x y : X}
  {a b : Lattice.Octant × Plane}

/-- **Squares of one part at an edge** are the only two there, of opposite signs. -/
theorem IsStackAt.two_at_edge (h : IsStackAt X τ lev lv v col) (hcol : IsStackColouring col)
    (hxw : edgeSign Subtype.val (fun t => τ t.1) x v w ≠ 0)
    (hyw : edgeSign Subtype.val (fun t => τ t.1) y v w ≠ 0) (hx : x.1 = octantFace v a.1 a.2)
    (hy : y.1 = octantFace v b.1 b.2) (hne : x ≠ y) (hP : viewPart col a = viewPart col b) :
    edgeSign Subtype.val (fun t => τ t.1) y v w = -edgeSign Subtype.val (fun t => τ t.1) x v w ∧
      ∀ e : X, edgeSign Subtype.val (fun t => τ t.1) e v w ≠ 0 → e = x ∨ e = y := by
  obtain ⟨k, φ, hk⟩ := h.exists_edgeCycle hcol
    (adjacent_of_boundary_ne_zero (right_ne_zero_of_mul hxw))
  obtain ⟨i, ei, hi⟩ := hk.exists_index hxw
  obtain ⟨j, ej, hj⟩ := hk.exists_index hyw
  obtain ⟨hs, honly⟩ := ((hk.table hi).2 j hj).1 (fun e => hne (Subtype.ext (by rw [ei, ej, e])))
    (by rw [← (hk.part i).2 a.1 a.2 (hx.symm.trans ei),
      ← (hk.part j).2 b.1 b.2 (hy.symm.trans ej), hP])
  refine ⟨(hk.sign_rules ei ej).2.2.2 hs, fun e he => ?_⟩
  obtain ⟨l, el, hl⟩ := hk.exists_index he
  rcases honly l hl with rfl | rfl
  exacts [.inl (Subtype.ext (el.trans ei.symm)), .inr (Subtype.ext (el.trans ej.symm))]

/-- **Squares of one part at an edge** are a step of a piece, and pass to one another. -/
theorem IsStackAt.step_of_part (h : IsStackAt X τ lev lv v col) (hcol : IsStackColouring col)
    (hcurve : IsCurve S next) (hv : v ∉ S)
    (hxw : edgeSign Subtype.val (fun t => τ t.1) x v w ≠ 0)
    (hyw : edgeSign Subtype.val (fun t => τ t.1) y v w ≠ 0) (hx : x.1 = octantFace v a.1 a.2)
    (hy : y.1 = octantFace v b.1 b.2) (hne : x ≠ y) (hP : viewPart col a = viewPart col b) :
    IsPieceStep S next (Subtype.val : X → Square) (fun t => τ t.1) x y ∧
      TonguePasses S next (Subtype.val : X → Square) (fun t => τ t.1) x y := by
  obtain ⟨hopp, hall⟩ := h.two_at_edge hcol hxw hyw hx hy hne hP
  have hc := curveChain_eq_zero_of_notMem hcurve (u := v) (v := w) (.inl hv)
  refine ⟨⟨v, w, hc, hxw, hyw, hall⟩, v, w, hc, hxw, hopp, fun e he => ?_⟩
  rcases hall e (by rw [he]; exact hxw) with rfl | rfl
  · rfl
  · rw [hopp] at he
    omega

/-- **Part `1` passes to both others.** -/
theorem IsStackAt.passes_of_one (h : IsStackAt X τ lev lv v col) (hcol : IsStackColouring col)
    (hcurve : IsCurve S next) (hv : v ∉ S)
    (hxw : edgeSign Subtype.val (fun t => τ t.1) x v w ≠ 0)
    (hyw : edgeSign Subtype.val (fun t => τ t.1) y v w ≠ 0) (hx : x.1 = octantFace v a.1 a.2)
    (hy : y.1 = octantFace v b.1 b.2) (hP : viewPart col a = 1) (hP' : viewPart col b ≠ 1) :
    TonguePasses S next (Subtype.val : X → Square) (fun t => τ t.1) x y := by
  obtain ⟨k, φ, hk⟩ := h.exists_edgeCycle hcol
    (adjacent_of_boundary_ne_zero (right_ne_zero_of_mul hxw))
  obtain ⟨i, ei, hi⟩ := hk.exists_index hxw
  obtain ⟨j, ej, hj⟩ := hk.exists_index hyw
  obtain ⟨hs, halone⟩ := ((hk.table hi).2 j hj).2.1
    ((hk.part i).2 a.1 a.2 (hx.symm.trans ei) ▸ hP)
    ((hk.part j).2 b.1 b.2 (hy.symm.trans ej) ▸ hP')
  refine ⟨v, w, curveChain_eq_zero_of_notMem hcurve (.inl hv), hxw,
    (hk.sign_rules ei ej).2.2.2 hs, fun e he => ?_⟩
  obtain ⟨l, el, hl⟩ := hk.exists_index (t := e) (by rw [he]; exact hxw)
  exact Subtype.ext (by rw [el, ei, halone l hl ((hk.sign_rules ei el).2.1.1 he)])

/-- **A pass at the vertex** stays in its part or leaves part `1`. -/
theorem IsStackAt.part_of_passes (h : IsStackAt X τ lev lv v col) (hcol : IsStackColouring col)
    (hxw : edgeSign Subtype.val (fun t => τ t.1) x v w ≠ 0)
    (hopp : edgeSign Subtype.val (fun t => τ t.1) y v w =
      -edgeSign Subtype.val (fun t => τ t.1) x v w)
    (halone : ∀ e : X, edgeSign Subtype.val (fun t => τ t.1) e v w =
      edgeSign Subtype.val (fun t => τ t.1) x v w → e = x)
    (hx : x.1 = octantFace v a.1 a.2) (hy : y.1 = octantFace v b.1 b.2) :
    viewPart col a = viewPart col b ∨ viewPart col a = 1 := by
  obtain ⟨k, φ, hk⟩ := h.exists_edgeCycle hcol
    (adjacent_of_boundary_ne_zero (right_ne_zero_of_mul hxw))
  obtain ⟨i, ei, hi⟩ := hk.exists_index hxw
  obtain ⟨j, ej, hj⟩ := hk.exists_index (t := y) (by rw [hopp]; exact neg_ne_zero.2 hxw)
  rw [(hk.part i).2 a.1 a.2 (hx.symm.trans ei), (hk.part j).2 b.1 b.2 (hy.symm.trans ej)]
  refine ((hk.table hi).2 j hj).2.2.1 ((hk.sign_rules ei ej).2.2.1 hopp) fun l hl hs => ?_
  have := halone ⟨_, (hk.mem l).2 hl⟩ ((hk.sign_rules ei rfl).2.1.2 hs)
  exact hk.inj (by rw [← ei, ← this])

/-- **A step of a piece at the vertex** stays in its part. -/
theorem IsStackAt.part_of_alone (h : IsStackAt X τ lev lv v col) (hcol : IsStackColouring col)
    (hxw : edgeSign Subtype.val (fun t => τ t.1) x v w ≠ 0)
    (hyw : edgeSign Subtype.val (fun t => τ t.1) y v w ≠ 0)
    (hall : ∀ e : X, edgeSign Subtype.val (fun t => τ t.1) e v w ≠ 0 → e = x ∨ e = y)
    (hx : x.1 = octantFace v a.1 a.2) (hy : y.1 = octantFace v b.1 b.2) :
    viewPart col a = viewPart col b := by
  obtain ⟨k, φ, hk⟩ := h.exists_edgeCycle hcol
    (adjacent_of_boundary_ne_zero (right_ne_zero_of_mul hxw))
  obtain ⟨i, ei, hi⟩ := hk.exists_index hxw
  obtain ⟨j, ej, hj⟩ := hk.exists_index hyw
  rw [(hk.part i).2 a.1 a.2 (hx.symm.trans ei), (hk.part j).2 b.1 b.2 (hy.symm.trans ej)]
  refine ((hk.table hi).2 j hj).2.2.2 fun l hl => ?_
  have hl' := (hk.sign_rules (i := l) (x := ⟨_, (hk.mem l).2 hl⟩) (y := ⟨_, (hk.mem l).2 hl⟩) rfl
    rfl).1
  rcases hall _ hl' with e | e
  exacts [.inl (hk.inj (by rw [← ei, ← e])), .inr (hk.inj (by rw [← ej, ← e]))]

/-- A face is on the edge of each axis along it. -/
theorem IsStackAt.edgeSign_ne_zero (h : IsStackAt X τ lev lv v col) {o : Lattice.Octant}
    {p r : Plane} (hp : p ≠ r) {s : X} (hs : s.1 = octantFace v o p) :
    edgeSign Subtype.val (fun t => τ t.1) s v (axisStep v r (o.side r)) ≠ 0 := by
  rw [h.edgeSign_face hp hs]
  obtain ⟨x, y, z⟩ := o
  split_ifs <;> cases r <;> cases p <;> cases x <;> cases y <;> cases z <;> decide +kernel

/-- **The squares of one part at a vertex are one chain** of steps of a piece and of passes. -/
theorem IsStackAt.linked (h : IsStackAt X τ lev lv v col) (hcol : IsStackColouring col)
    (hcurve : IsCurve S next) (hv : v ∉ S) (hx : x.1 = octantFace v a.1 a.2)
    (hy : y.1 = octantFace v b.1 b.2) (hP : viewPart col a = viewPart col b) :
    ReflTransGen (IsPieceStep S next (Subtype.val : X → Square) fun t => τ t.1) x y ∧
      ReflTransGen (TonguePasses S next (Subtype.val : X → Square) fun t => τ t.1) x y := by
  have hsteps := hcol.linked a b ((h a.1 a.2).1.1 (hx ▸ x.2)) ((h b.1 b.2).1.1 (hy ▸ y.2)) hP
  clear hP
  induction hsteps generalizing y with
  | refl => rw [show y = x from Subtype.ext (hy.trans hx.symm)]; exact ⟨.refl, .refl⟩
  | @tail c d _ hcd ih =>
    obtain ⟨hsc, -, hPcd, r, hrc, hrd, hside⟩ := hcd
    obtain ⟨s, hs⟩ : ∃ s : X, s.1 = octantFace v c.1 c.2 := ⟨⟨_, (h c.1 c.2).1.2 hsc⟩, rfl⟩
    obtain ⟨i₁, i₂⟩ := ih hs
    by_cases e : s = y
    · exact e ▸ ⟨i₁, i₂⟩
    have hsy : edgeSign Subtype.val (fun t => τ t.1) y v (axisStep v r (c.1.side r)) ≠ 0 :=
      hside ▸ h.edgeSign_ne_zero (Ne.symm hrd) hy
    obtain ⟨k₁, k₂⟩ := h.step_of_part hcol hcurve hv (h.edgeSign_ne_zero (Ne.symm hrc) hs) hsy
      hs hy e hPcd
    exact ⟨i₁.tail k₁, i₂.tail k₂⟩

end FloerLinks.Detection
