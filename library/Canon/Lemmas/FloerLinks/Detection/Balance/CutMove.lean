/-
Lemmas only: a sampled chain whose squares change inside a sheet near some vertices stays sampled.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.LocalMove
import Canon.Lemmas.FloerLinks.Detection.Lattice.SectorBody

/-!
# Changes inside one sheet

Near a point inside a sheet the squares separate two colours of cubes, with one negative side
(`FloerLinks.Detection.IsCutAt`).  If the colours of the octants at a vertex are acute and do
not pinch at an edge (`FloerLinks.Detection.IsSmoothColouring`, decidable), the sheets there
are acute, every square is the sole free one, and round every edge are two squares of opposite signs.

So a sampled chain stays sampled when its squares change only among those with all vertices in a
set `W` off the curve and, at the vertices of `W`, the new ones are such a cut of one level and
are linked along it (`FloerLinks.Detection.IsSampledChain.of_cut`): this covers a bump of cubes
pushed across a flat spot.  Exactness is a hypothesis there.
-/

open Grid.Cubical Relation

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace SameSector IsExposed IsAcuteAt)

/-- The squares at `v` separate the colours of the octants, with the colour `true` on their
negative sides. -/
def IsCutAt (X : Finset Square) (τ : Square → ℤˣ) (v : Vertex) (col : Lattice.Octant → Bool) :
    Prop :=
  ∀ o p, (octantFace v o p ∈ X ↔ col o ≠ col (o.flip p)) ∧
    (octantFace v o p ∈ X → (o.side p == (octantFace v o p).negSide (τ (octantFace v o p))) = col o)

/-- No colour is seen from both sides of an axis and no two opposite corners at an edge have one
colour without a neighbour. -/
def IsSmoothColouring (col : Lattice.Octant → Bool) : Prop :=
  (∀ o o' p, col o = col o' → col o ≠ col (o.flip p) → col o' ≠ col (o'.flip p) →
    o.side p = o'.side p) ∧
  ∀ o f g, f ≠ g → col o ≠ col (o.flip f) → col o ≠ col (o.flip g) →
    col ((o.flip f).flip g) ≠ col o

instance (col : Lattice.Octant → Bool) : Decidable (IsSmoothColouring col) :=
  decidable_of_iff
    ((∀ o o', ∀ p ∈ [Plane.xy, Plane.xz, Plane.yz], col o = col o' → col o ≠ col (o.flip p) →
        col o' ≠ col (o'.flip p) → o.side p = o'.side p) ∧
      ∀ o, ∀ f ∈ [Plane.xy, Plane.xz, Plane.yz], ∀ g ∈ [Plane.xy, Plane.xz, Plane.yz], f ≠ g →
        col o ≠ col (o.flip f) → col o ≠ col (o.flip g) → col ((o.flip f).flip g) ≠ col o)
    ⟨fun h => ⟨fun o o' p => h.1 o o' p (by cases p <;> simp),
      fun o f g => h.2 o f (by cases f <;> simp) g (by cases g <;> simp)⟩,
      fun h => ⟨fun o o' p _ => h.1 o o' p, fun o f _ g _ => h.2 o f g⟩⟩

/-- Every colouring is that of a body. -/
theorem exists_inBody_eq (col : Lattice.Octant → Bool) :
    ∃ a b c d e f g h, Lattice.inBody a b c d e f g h = col :=
  ⟨col (false, false, false), col (false, false, true), col (false, true, false),
    col (false, true, true), col (true, false, false), col (true, false, true),
    col (true, true, false), col (true, true, true),
    funext fun ⟨i, j, k⟩ => by cases i <;> cases j <;> cases k <;> rfl⟩

/-- One step outwards among the octants of one colour. -/
def growColour (col : Lattice.Octant → Bool) (L : List Lattice.Octant) : List Lattice.Octant :=
  ([false, true].flatMap fun i => [false, true].flatMap fun j =>
      [(i, j, false), (i, j, true)]).filter fun b =>
    L.contains b || L.any fun a => col a == col b &&
      [Plane.xy, Plane.xz, Plane.yz].any fun p => a.flip p == b

/-- The octants of one colour of a smooth colouring are connected. -/
theorem growColour_table : ∀ a b c d e f g h : Bool,
    let col := Lattice.inBody a b c d e f g h
    IsSmoothColouring col →
      ∀ o o', col o = col o' → o' ∈ (growColour col)^[4] [o] := by
  decide +kernel

variable {X X' : Finset Square} {τ τ' : Square → ℤˣ} {v : Vertex} {col : Lattice.Octant → Bool}

/-- A sector of a cut has one colour. -/
theorem IsCutAt.colour_eq (h : IsCutAt X τ v col) {o o' : Lattice.Octant}
    (hs : SameSector (Set.range (Subtype.val : X → Square)) v o o') : col o = col o' := by
  induction hs with
  | refl => rfl
  | @tail a b _ hab ih =>
    obtain ⟨p, hp, rfl⟩ := hab
    rw [ih]
    by_contra hne
    exact hp (mem_range_val.2 ((h a p).1.2 hne))

/-- **A smooth cut is acute.** -/
theorem IsCutAt.isAcuteAt (h : IsCutAt X τ v col) (hcol : IsSmoothColouring col) :
    IsAcuteAt (Set.range (Subtype.val : X → Square)) v := fun o o' p hs he he' =>
  hcol.1 o o' p (h.colour_eq hs) ((h o p).1.1 (mem_range_val.1 he))
    ((h o' p).1.1 (mem_range_val.1 he'))

/-- **All sectors of a cut see one sign.** -/
theorem IsCutAt.seesOneSign (h : IsCutAt X τ v col) (o : Lattice.Octant) :
    SeesOneSign (Subtype.val : X → Square) (fun t => τ t.1) v o :=
  ⟨col o, fun o' p t hs e => by
    simp only [e, h.colour_eq hs]
    exact (h o' p).2 (e ▸ t.2)⟩

/-- A colour of a smooth cut is one sector. -/
theorem IsCutAt.sameSector (h : IsCutAt X τ v col) (hcol : IsSmoothColouring col)
    {o o' : Lattice.Octant} (he : col o = col o') :
    SameSector (Set.range (Subtype.val : X → Square)) v o o' := by
  obtain ⟨x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇, hbody⟩ := exists_inBody_eq col
  suffices hgrow : ∀ n a, a ∈ (growColour col)^[n] [o] →
      SameSector (Set.range (Subtype.val : X → Square)) v o a by
    refine hgrow 4 o' ?_
    subst hbody
    exact growColour_table x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ hcol o o' he
  intro n
  induction n with
  | zero => intro a ha; rw [List.mem_singleton.1 ha]; exact .refl
  | succ n ih =>
    intro b hb
    rw [Function.iterate_succ_apply'] at hb
    simp only [growColour, List.mem_filter, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true,
      Bool.and_eq_true, beq_iff_eq] at hb
    rcases hb.2 with hb | ⟨a, ha, hab, p, -, rfl⟩
    · exact ih b hb
    · exact (ih a ha).tail ⟨p, fun hp => (h a p).1.1 (mem_range_val.1 hp) hab, rfl⟩

/-- **Every square of a smooth cut is the sole free one.** -/
theorem IsCutAt.isSoleFreeAt (h : IsCutAt X τ v col) (hcol : IsSmoothColouring col) (t : X)
    (hv : v ∈ squareVertices t.1) :
    IsSoleFreeAt (Subtype.val : X → Square) (fun t => τ t.1) t v := by
  obtain ⟨o, hface, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 hv) true
  refine ⟨o, _, hface.symm, h.seesOneSign o, h.seesOneSign _, fun o' _ => ?_⟩
  have hne := (h o t.1.plane).1.1 (by rw [hface]; exact t.2)
  by_cases he : col o' = col o
  · exact .inl (h.sameSector hcol he)
  · refine .inr (h.sameSector hcol ?_)
    revert hne he
    cases col o <;> cases col o' <;> cases col (o.flip t.1.plane) <;> decide

/-- The two squares of a smooth cut round an edge. -/
theorem IsCutAt.exists_pair (h : IsCutAt X τ v col) (hcol : IsSmoothColouring col) {w : Vertex}
    {t : X} (ht : (t.1).boundary v w ≠ 0) :
    ∃ r r' : X, edgeSign Subtype.val (fun t => τ t.1) r v w ≠ 0 ∧
      edgeSign Subtype.val (fun t => τ t.1) r' v w =
        -edgeSign Subtype.val (fun t => τ t.1) r v w ∧
      ∀ e : X, edgeSign Subtype.val (fun t => τ t.1) e v w ≠ 0 → e = r ∨ e = r' := by
  obtain ⟨rr, ε, rfl⟩ := exists_axisStep_eq (adjacent_of_boundary_ne_zero ht)
  obtain ⟨o, rfl, hf, hface⟩ := exists_face_of_boundary_ne_zero ht
  obtain ⟨t, htX⟩ := t
  simp only at hface ht hf
  set f := t.plane with hfdef
  obtain ⟨g, hg, hfg⟩ : ∃ g : Plane, g ≠ rr ∧ f ≠ g := by
    cases f <;> cases rr <;> first
      | exact absurd rfl hf
      | exact ⟨.xy, by decide, by decide⟩
      | exact ⟨.xz, by decide, by decide⟩
      | exact ⟨.yz, by decide, by decide⟩
  -- the signs of faces at the edge
  set E := fun s : X => edgeSign Subtype.val (fun t => τ t.1) s v (axisStep v rr (o.side rr))
  have hE : ∀ (a : Lattice.Octant) (p : Plane) (s : X), a.side rr = o.side rr → p ≠ rr →
      s.1 = octantFace v a p →
        E s = (if col a then -1 else 1) * (octantOrientation a * planeTurn rr p) := by
    intro a p s ha hp e
    have h₁ := side_beq_negSide (sq := (Subtype.val : X → Square)) (τ := fun t => τ t.1)
      (r := rr) hp e
    rw [e, (h a p).2 (e ▸ s.2), ha] at h₁
    have hu : E s = 1 ∨ E s = -1 := by
      simp only [E, edgeSign, e, ← ha]
      rcases Int.units_eq_one_or (τ (octantFace v a p)) with e' | e' <;>
        rcases boundary_octantFace_units (v := v) hp a with e'' | e'' <;> simp [e', e'']
    have hc : octantOrientation a * planeTurn rr p = 1 ∨ octantOrientation a * planeTurn rr p = -1 := by
      obtain ⟨x, y, z⟩ := a
      revert hp
      cases rr <;> cases p <;> cases x <;> cases y <;> cases z <;> decide +kernel
    change col a = decide (E s * octantOrientation a * planeTurn rr p = -1) at h₁
    rw [h₁, mul_assoc]
    rcases hu with e' | e' <;> rcases hc with e'' | e'' <;> simp [e', e'']
  have hturn : planeTurn rr g = -planeTurn rr f := by
    revert hf hg hfg
    cases rr <;> cases f <;> cases g <;> decide
  have hside : ∀ (a : Lattice.Octant) {p : Plane}, p ≠ rr → (a.flip p).side rr = a.side rr :=
    fun a _ hp => Lattice.Octant.side_flip_of_ne a (Ne.symm hp)
  have hmem : ∀ a p, col a ≠ col (a.flip p) → octantFace v a p ∈ X := fun a p => (h a p).1.2
  have hA : col o ≠ col (o.flip f) := (h o f).1.1 (hface ▸ htX)
  have hcommute : (o.flip f).flip g = (o.flip g).flip f := by
    obtain ⟨x, y, z⟩ := o
    cases f <;> cases g <;> simp [Lattice.Octant.flip]
  -- any square at the edge is an exposed one of the four faces
  have hall : ∀ e : X, E e ≠ 0 → (e.1 = t) ∨
      (col o ≠ col (o.flip g) ∧ e.1 = octantFace v o g) ∨
      (col (o.flip g) ≠ col ((o.flip f).flip g) ∧ e.1 = octantFace v (o.flip g) f) ∨
      (col (o.flip f) ≠ col ((o.flip f).flip g) ∧ e.1 = octantFace v (o.flip f) g) := by
    intro e he
    obtain ⟨a, ha, hp, hea⟩ := exists_face_of_boundary_ne_zero (s := e.1) (v := v) (r := rr)
      (ε := o.side rr) (fun h0 => he (by simp [E, edgeSign, h0]))
    have hexp := (h a e.1.plane).1.1 (hea ▸ e.2)
    have hplane : e.1.plane = f ∨ e.1.plane = g := by
      revert hp hf hg hfg
      cases e.1.plane <;> cases rr <;> cases f <;> cases g <;> decide
    rcases hplane with hpl | hpl <;> rw [hpl] at hea hexp <;>
      rcases eq_or_eq_of_side_eq hf hg hfg o a ha with rfl | rfl | rfl | rfl <;>
      try simp only [Lattice.Octant.flip_flip, Lattice.octantFace_flip] at hea hexp
    · exact Or.inl (hea.trans hface.symm)
    · exact Or.inl (hea.trans hface.symm)
    · exact Or.inr (Or.inr (Or.inl ⟨by rwa [← hcommute] at hexp, hea⟩))
    · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
      · rw [hcommute, Lattice.Octant.flip_flip, ← hcommute] at hexp
        exact hexp.symm
      · rw [hea, hcommute, Lattice.octantFace_flip]
    · exact Or.inr (Or.inl ⟨hexp, hea⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hexp, hea⟩))
    · exact Or.inr (Or.inl ⟨hexp.symm, hea⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hexp.symm, hea⟩))
  have hEt : E ⟨t, htX⟩ = (if col o then -1 else 1) * (octantOrientation o * planeTurn rr f) :=
    hE o f _ rfl hf hface
  have hne : E ⟨t, htX⟩ ≠ 0 := mul_ne_zero (Units.ne_zero _) ht
  refine (?_ : ∃ r' : X, E r' = -E ⟨t, htX⟩ ∧ ∀ e, E e ≠ 0 → e = ⟨t, htX⟩ ∨ e = r').elim
    fun r' hr' => ⟨⟨t, htX⟩, r', hne, hr'.1, hr'.2⟩
  by_cases hB : col o ≠ col (o.flip g)
  · refine ⟨⟨_, hmem o g hB⟩, ?_, fun e he => ?_⟩
    · rw [hE o g _ rfl hg rfl, hEt, hturn]
      ring
    · have hd : col ((o.flip f).flip g) = col (o.flip f) := by
        have := hcol.2 o f g hfg hA hB
        revert this hA
        cases col o <;> cases col (o.flip f) <;> cases col ((o.flip f).flip g) <;> decide
      rcases hall e he with h' | ⟨-, h'⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩
      · exact Or.inl (Subtype.ext h')
      · exact Or.inr (Subtype.ext h')
      · refine absurd ?_ h₁
        rw [hd]
        revert hA hB
        cases col o <;> cases col (o.flip f) <;> cases col (o.flip g) <;> decide
      · exact absurd hd.symm h₁
  · rw [not_not] at hB
    by_cases hC : col (o.flip g) ≠ col ((o.flip f).flip g)
    · refine ⟨⟨_, hmem (o.flip g) f (hcommute ▸ hC)⟩, ?_, fun e he => ?_⟩
      · rw [hE (o.flip g) f _ (hside o hg) hf rfl, hEt, octantOrientation_flip, ← hB]
        ring
      · rcases hall e he with h' | ⟨h₁, -⟩ | ⟨-, h'⟩ | ⟨h₁, -⟩
        · exact Or.inl (Subtype.ext h')
        · exact absurd hB h₁
        · exact Or.inr (Subtype.ext h')
        · refine absurd ?_ h₁
          revert hA hC
          rw [← hB]
          cases col o <;> cases col (o.flip f) <;> cases col ((o.flip f).flip g) <;> decide
    · rw [not_not] at hC
      have hD : col (o.flip f) ≠ col ((o.flip f).flip g) := by
        rw [← hC, ← hB]
        exact hA.symm
      refine ⟨⟨_, hmem (o.flip f) g hD⟩, ?_, fun e he => ?_⟩
      · rw [hE (o.flip f) g _ (hside o hf) hg rfl, hEt, octantOrientation_flip, hturn]
        revert hA
        cases col o <;> cases col (o.flip f) <;> simp
      · rcases hall e he with h' | ⟨h₁, -⟩ | ⟨h₁, -⟩ | ⟨-, h'⟩
        · exact Or.inl (Subtype.ext h')
        · exact absurd hB h₁
        · exact absurd hC h₁
        · exact Or.inr (Subtype.ext h')

variable {lev lev' : Square → ℕ} {lo hi : Vertex} {S : Finset Vertex}
  {next : Equiv.Perm Vertex}

/-- Two squares of a cut at an edge pass to one another. -/
theorem IsCutAt.tonguePasses (h : IsCutAt X τ v col) (hcol : IsSmoothColouring col)
    (hcurve : IsCurve S next) (hv : v ∉ S) {w : Vertex} {t t' : X} (hne : t ≠ t')
    (ht : (t.1).boundary v w ≠ 0) (ht' : (t'.1).boundary v w ≠ 0) :
    TonguePasses S next (Subtype.val : X → Square) (fun t => τ t.1) t t' := by
  obtain ⟨r, r', hr, hr', hall⟩ := h.exists_pair hcol ht
  have he : ∀ s : X, (s.1).boundary v w ≠ 0 →
      edgeSign (Subtype.val : X → Square) (fun t => τ t.1) s v w ≠ 0 := fun s hs =>
    mul_ne_zero (Units.ne_zero _) hs
  refine ⟨v, w, curveChain_eq_zero_of_notMem hcurve (.inl hv), he t ht, ?_, fun e hee => ?_⟩
  · rcases hall t (he t ht) with rfl | rfl <;> rcases hall t' (he t' ht') with rfl | rfl
    · exact absurd rfl hne
    · exact hr'
    · rw [hr', neg_neg]
    · exact absurd rfl hne
  · have := hall e (by rw [hee]; exact he t ht)
    rcases hall t (he t ht) with rfl | rfl <;> rcases this with rfl | rfl <;>
      first | rfl | (rw [hr'] at hee; omega)

open Classical in
/-- **A change inside one sheet keeps a chain sampled.**  Squares without all vertices in `W` are
unchanged; at the vertices of `W`, off the curve, the new squares are a smooth cut of one level,
and those that meet `W` are linked by passes; exactness of the new chain is given. -/
theorem IsSampledChain.of_cut
    (h : IsSampledChain lo hi S next (Subtype.val : X → Square) (fun t => τ t.1) fun t => lev t.1)
    (W : Finset Vertex) (hWS : ∀ v ∈ W, v ∉ S)
    (hsame : ∀ s, ¬ squareVertices s ⊆ W →
      (s ∈ X' ↔ s ∈ X) ∧ (s ∈ X → τ' s = τ s ∧ lev' s = lev s))
    (hcut : ∀ v ∈ W, ∃ col, IsSmoothColouring col ∧ IsCutAt X' τ' v col)
    (m : ℕ) (hlev : ∀ s ∈ X', ∀ v ∈ W, v ∈ squareVertices s → lev' s = m)
    (hroom : ∀ v ∈ W, ∀ o, IsBoxCube lo hi (Lattice.octantCube v o))
    (hold : ∃ s ∈ X, ∃ v ∈ W, v ∈ squareVertices s)
    (hlink : ∀ t t' : X', (∃ v ∈ W, v ∈ squareVertices t.1) →
      (∃ v ∈ W, v ∈ squareVertices t'.1) →
        ReflTransGen (TonguePasses S next (Subtype.val : X' → Square) fun t => τ' t.1) t t')
    (hexact : ∀ ε : ℤˣ, ∀ neg : Square → Bool, (∀ t : X', neg t.1 = t.1.negSide (ε * τ' t.1)) →
      ∀ A : Square → ℚ,
        (∀ b : Vertex, b.level % 2 = 1 → ∃ u : Vertex → ℚ,
          IsCubeCoboundary lo hi (Set.range (Subtype.val : X' → Square)) neg A u
            fun s => s.IsRowEnd b) →
        ∃ G, IsCubeCoboundary lo hi (Set.range (Subtype.val : X' → Square)) neg A G fun _ => True) :
    IsSampledChain lo hi S next (Subtype.val : X' → Square) (fun t => τ' t.1)
      fun t => lev' t.1 := by
  obtain ⟨s, hs, hms⟩ := hold
  refine h.of_local W hWS hsame hroom (fun v hv => ?_) (fun v hv t ht => ?_) (fun u hu v t ht => ?_)
    () (fun _ => ()) (fun _ => ()) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => .inl rfl)
    (fun t t' ht ht' _ => hlink t t' ht ht') ⟨s, hs, hms, rfl⟩ hexact
  · obtain ⟨col, hcol, hc⟩ := hcut v hv
    exact hc.isAcuteAt hcol
  · obtain ⟨col, hcol, hc⟩ := hcut v hv
    exact ⟨t, hc.isSoleFreeAt hcol t ht⟩
  · obtain ⟨col, hcol, hc⟩ := hcut u hu
    obtain ⟨r, r', hr, hr', hall⟩ := hc.exists_pair hcol (right_ne_zero_of_mul ht)
    have hne : edgeSign Subtype.val (fun t => τ' t.1) r' u v ≠ 0 := by
      rw [hr']; exact neg_ne_zero.2 hr
    exact ⟨r, r',
      by rw [hlev _ r.2 u hu (mem_squareVertices_of_boundary (right_ne_zero_of_mul hr)).1,
        hlev _ r'.2 u hu (mem_squareVertices_of_boundary (right_ne_zero_of_mul hne)).1],
      hr, hr', fun e he h₁ h₂ => ((hall e he).elim h₁ h₂).elim⟩

end FloerLinks.Detection
