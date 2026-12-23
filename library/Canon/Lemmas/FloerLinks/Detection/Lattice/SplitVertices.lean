/-
Lemmas only: free squares and curve vertices of a split by a slab.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitSampled
import Canon.Lemmas.FloerLinks.Detection.Refinement.OctantPotential
import Canon.Lemmas.FloerLinks.Detection.Tongue.Sector

/-!
# The sectors at a vertex of a new square

A new square at a vertex is inside the split region.  If no old square is at the vertex the slab
and its complement are the two sectors, and each sees one sign.  Otherwise each colour of an old
sector reaches every old face of the sector up to flips off the coarse planes, which keep the face
and its sign.  So a sector of two signs gives sectors of two signs, and a sector of one sign gives
one of one sign: that whose new faces have this sign.  An old square has a closed side, so one of
the two sectors of the old free square is unchanged and the free square moves along the sheet
(`FloerLinks.Lattice.Layout.exists_isSoleFreeAt_split`).  At the curve every sector keeps both
signs (`FloerLinks.Lattice.Layout.not_seesOneSign_split`).  So a split is an insertion as soon
as the entries hold (`FloerLinks.Lattice.Layout.isSampledInsertion_split_of_zone`).
-/

open Grid.Cubical Relation
open FloerLinks.Detection (IsSoleFreeAt SeesOneSign squareVertices mem_squareVertices
  mem_squareVertices_of_boundary_ne_zero edgeSign)

namespace FloerLinks.Lattice

namespace Layout

variable {L : Layout} {M : ℕ} {slab : Finset Vertex} {above : Vertex → Bool} {c₁ : Vertex}
  {K : Set Vertex} {S : Finset Vertex} {next : Equiv.Perm Vertex} {v : Vertex} {o a : Octant}
  {p : Plane}

/-- Whether a square shows an octant its negative side. -/
def faceSign (L : Layout) (v : Vertex) (a : Octant) (p : Plane) : Bool :=
  a.side p == L.neg (octantFace v a p)

/-- From the other side a square shows the other sign. -/
theorem faceSign_flip (L : Layout) (v : Vertex) (a : Octant) (p : Plane) :
    L.faceSign v (a.flip p) p = !L.faceSign v a p := by
  simp only [faceSign, octantFace_flip, Octant.side_flip_self]
  cases a.side p <;> cases L.neg (octantFace v a p) <;> rfl

/-- A sector sees one sign when the squares of the layout show it one. -/
theorem seesOneSign_layout_iff (L : Layout) (v : Vertex) (o : Octant) :
    SeesOneSign (fun t : L.squares => (t : Square)) (fun t => L.orientation t) v o ↔
      ∃ b : Bool, ∀ a p, SameSector L.sheets v o a → IsExposed L.sheets v a p →
        L.faceSign v a p = b := by
  have hr : Set.range (fun t : L.squares => (t : Square)) = L.sheets := Subtype.range_coe
  simp only [SeesOneSign, hr, negSide_orientation]
  refine exists_congr fun b => forall_congr' fun a => forall_congr' fun p =>
    ⟨fun h hs he => h ⟨_, he⟩ hs rfl, fun h t hs ht => ?_⟩
  rw [ht]
  exact h hs (show octantFace v a p ∈ L.sheets from ht ▸ t.2)

/-- A sector without sheets is the whole star of the vertex. -/
theorem sameSector_of_forall_not {sheets : Set Square}
    (h : ∀ a p, SameSector sheets v o a → ¬IsExposed sheets v a p) (b : Octant) :
    SameSector sheets v o b := by
  have step : ∀ (q : Plane) (t : Bool) (a : Octant), SameSector sheets v o a → ∃ a',
      SameSector sheets v o a' ∧ a'.side q = t ∧ ∀ s, s ≠ q → a'.side s = a.side s := by
    intro q t a ha
    by_cases e : a.side q = t
    · exact ⟨a, ha, e, fun _ _ => rfl⟩
    · refine ⟨a.flip q, ha.trans (SameSector.flip (h a q ha)), ?_, fun s hs => a.side_flip_of_ne hs⟩
      rw [Octant.side_flip_self]
      cases hb : a.side q <;> cases t <;> simp_all
  obtain ⟨a₁, h₁, e₁, -⟩ := step .yz (b.side .yz) o .refl
  obtain ⟨a₂, h₂, e₂, f₂⟩ := step .xz (b.side .xz) a₁ h₁
  obtain ⟨a₃, h₃, e₃, f₃⟩ := step .xy (b.side .xy) a₂ h₂
  have e : a₃ = b := Octant.ext_side fun q => by
    cases q
    · exact e₃
    · exact (f₃ _ (by decide)).trans e₂
    · exact (f₃ _ (by decide)).trans ((f₂ _ (by decide)).trans e₁)
  exact e ▸ h₃

open Classical in
/-- **Each colour of a sector reaches each old face up to flips off the coarse planes**: some
octant of the colour of `b` meets the coarse square of the face at `a` from the same side. -/
theorem exists_sameFace (hM : 0 < M)
    (hline : ∀ o e a p q, IsExposed (L.refined M).sheets v o e →
      SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
        ¬IsExposed (L.refined M).sheets v a p →
          (octantCube v (a.flip p) ∈ slab ↔ octantCube v a ∈ slab))
    (he : IsExposed (L.refined M).sheets v a p) {b : Octant}
    (hb : SameSector (L.refined M).sheets v a b) :
    ∃ a', IsExposed (L.refined M).sheets v a' p ∧
      (L.refined M).faceSign v a' p = (L.refined M).faceSign v a p ∧
      SameSector (L.refined M).sheets v a a' ∧
      SameSector (L.refined M).sheets v (a.flip p) (a'.flip p) ∧
      (octantCube v a' ∈ slab ↔ octantCube v b ∈ slab) := by
  set old := (L.refined M).sheets with hold
  let step := fun x y : Octant => ∃ q, OnCoarse M v q ∧ ¬IsExposed old v x q ∧ y = x.flip q
  suffices ∃ a', IsExposed old v a' p ∧
      (L.refined M).faceSign v a' p = (L.refined M).faceSign v a p ∧
      SameSector old v a a' ∧ SameSector old v (a.flip p) (a'.flip p) ∧
      ReflTransGen step a' b by
    obtain ⟨a', h₁, h₂, h₃, h₄, hpath⟩ := this
    refine ⟨a', h₁, h₂, h₃, h₄, ?_⟩
    clear hb h₂ h₄
    -- free steps on coarse planes keep the colour
    suffices SameSector old v a b ∧ (octantCube v a' ∈ slab ↔ octantCube v b ∈ slab) from this.2
    induction hpath with
    | refl => exact ⟨h₃, Iff.rfl⟩
    | @tail x y _ hxy ih =>
      obtain ⟨q, hq, hn, rfl⟩ := hxy
      refine ⟨ih.1.trans (SameSector.flip hn), ?_⟩
      obtain ⟨t, htq, ht⟩ : ∃ t, t ≠ q ∧ OnCoarse M v t := by
        by_contra hno
        push Not at hno
        have hp : p = q := by_contra fun hpq =>
          hno p hpq ((isExposed_refine_iff hM (mem_refined hM)).1 he).1
        exact hn (hp ▸ isExposed_refined_of_sameSector hM (hp ▸ hno) he ih.1)
      exact ih.2.trans (hline a p x q t he ih.1 htq.symm hq ht hn).symm
  induction hb with
  | refl => exact ⟨a, he, rfl, .refl, .refl, .refl⟩
  | @tail x y _ hxy ih =>
    obtain ⟨a', h₁, h₂, h₃, h₄, hpath⟩ := ih
    obtain ⟨q, hn, rfl⟩ := hxy
    by_cases hq : OnCoarse M v q
    · exact ⟨a', h₁, h₂, h₃, h₄, hpath.tail ⟨q, hq, hn, rfl⟩⟩
    -- translate along an axis off the coarse planes
    have hfree : ∀ c, ¬IsExposed old v c q := fun c hc =>
      hq ((isExposed_refine_iff hM (mem_refined hM)).1 hc).1
    have hqp : p ≠ q := fun e => hfree a' (e ▸ h₁)
    obtain ⟨hexp, hneg⟩ := (isFlatAlong_refined (o := a') hM hq a' .refl).2 p h₁
    refine ⟨a'.flip q, hexp, ?_, h₃.trans (SameSector.flip (hfree _)), ?_, ?_⟩
    · rw [← h₂, faceSign, faceSign, Octant.side_flip_of_ne _ hqp, hneg]
    · rw [Octant.flip_flip_comm]
      exact h₄.trans (SameSector.flip (hfree _))
    · refine ReflTransGen.lift (fun c => c.flip q) (fun c d hcd => ?_) _ _ hpath
      obtain ⟨s, hs, hns, rfl⟩ := hcd
      refine ⟨s, hs, fun h => hns ?_, Octant.flip_flip_comm ..⟩
      simpa using isExposed_refined_flip hM hq h

/-- An old square shows after the split the sign it showed. -/
theorem faceSign_split_of_mem (he : IsExposed (L.refined M).sheets v a p) :
    (L.split M slab above).faceSign v a p = (L.refined M).faceSign v a p := by
  rw [faceSign, faceSign, split_neg_of_mem he]

/-- A sector of two signs keeps two signs in each colour: one sign after the split is one before. -/
theorem seesOneSign_of_split (hM : 0 < M) (hacute : IsAcuteAt (L.refined M).sheets v)
    (hunate : ∀ o, ∃ P : Set Vertex, IsUnateAt P v ∧ ∀ a,
      SameSector (L.refined M).sheets v o a → (octantCube v a ∈ slab ↔ octantCube v a ∈ P))
    (hline : ∀ o e a p q, IsExposed (L.refined M).sheets v o e →
      SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
        ¬IsExposed (L.refined M).sheets v a p →
          (octantCube v (a.flip p) ∈ slab ↔ octantCube v a ∈ slab))
    (h : SeesOneSign (fun t : (L.split M slab above).squares => (t : Square))
      (fun t => (L.split M slab above).orientation t) v o) :
    SeesOneSign (fun t : (L.refined M).squares => (t : Square))
      (fun t => (L.refined M).orientation t) v o := by
  classical
  have hsplit := isSplitAt_split L M slab above v
  rw [seesOneSign_layout_iff] at h ⊢
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun a p ha he => ?_⟩
  obtain ⟨a', he', hsign, hsec, -, hcol⟩ := exists_sameFace hM hline he ha.symm
  rw [← hsign, ← faceSign_split_of_mem he']
  exact hb a' p (((isTameColouring_split hM hacute hunate hline).sameSector_iff hsplit).2
    ⟨ha.trans hsec, decide_eq_decide.2 hcol⟩) ((hsplit a' p).2 (.inl he'))

/-- A sector not cut by the slab keeps its one sign. -/
theorem seesOneSign_split_of_constant
    (hconst : ∀ a, SameSector (L.refined M).sheets v o a →
      (octantCube v a ∈ slab ↔ octantCube v o ∈ slab))
    (h : SeesOneSign (fun t : (L.refined M).squares => (t : Square))
      (fun t => (L.refined M).orientation t) v o) :
    SeesOneSign (fun t : (L.split M slab above).squares => (t : Square))
      (fun t => (L.split M slab above).orientation t) v o := by
  classical
  have hsplit := isSplitAt_split L M slab above v
  rw [seesOneSign_layout_iff] at h ⊢
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun a p ha he => ?_⟩
  have hs := (hsplit.sameSector ha).1
  have hold : IsExposed (L.refined M).sheets v a p := by
    by_contra hn
    refine ((hsplit a p).1 he).elim hn fun hne => hne (decide_eq_decide.2 ?_)
    exact (hconst _ (hs.trans (SameSector.flip hn))).trans (hconst a hs).symm
  rw [faceSign_split_of_mem hold]
  exact hb a p hs hold

open Classical in
/-- **A sector of one sign gives one**, at an octant that meets the coarse square of each face,
and no other. -/
theorem exists_seesOneSign_split (hM : 0 < M) (hacute : IsAcuteAt (L.refined M).sheets v)
    (hunate : ∀ o, ∃ P : Set Vertex, IsUnateAt P v ∧ ∀ a,
      SameSector (L.refined M).sheets v o a → (octantCube v a ∈ slab ↔ octantCube v a ∈ P))
    (hside : ∀ a b c, SameSector (L.refined M).sheets v c a →
      SameSector (L.refined M).sheets v c b → octantCube v c ∈ slab → octantCube v a ∉ slab →
        octantCube v b ∉ slab → above (octantCube v a) = above (octantCube v b))
    (hline : ∀ o e a p q, IsExposed (L.refined M).sheets v o e →
      SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
        ¬IsExposed (L.refined M).sheets v a p →
          (octantCube v (a.flip p) ∈ slab ↔ octantCube v a ∈ slab))
    (he : IsExposed (L.refined M).sheets v o p)
    (h : SeesOneSign (fun t : (L.refined M).squares => (t : Square))
      (fun t => (L.refined M).orientation t) v o) :
    ∃ o₁, IsExposed (L.refined M).sheets v o₁ p ∧ SameSector (L.refined M).sheets v o o₁ ∧
      SameSector (L.refined M).sheets v (o.flip p) (o₁.flip p) ∧
      SeesOneSign (fun t : (L.split M slab above).squares => (t : Square))
        (fun t => (L.split M slab above).orientation t) v o₁ ∧
      ∀ o', SameSector (L.refined M).sheets v o o' →
        SeesOneSign (fun t : (L.split M slab above).squares => (t : Square))
          (fun t => (L.split M slab above).orientation t) v o' →
          SameSector (L.split M slab above).sheets v o' o₁ := by
  set old := (L.refined M).sheets with hold
  set L' := L.split M slab above with hL'
  have hsplit : IsSplitAt old L'.sheets v fun o => decide (octantCube v o ∈ slab) :=
    isSplitAt_split L M slab above v
  have htame := isTameColouring_split hM hacute hunate hline
  have hsec : ∀ {x y}, SameSector old v x y →
      (octantCube v y ∈ slab ↔ octantCube v x ∈ slab) → SameSector L'.sheets v x y :=
    fun hs hc => (htame.sameSector_iff hsplit).2 ⟨hs, decide_eq_decide.2 hc⟩
  by_cases hconst : ∀ a, SameSector old v o a →
      (octantCube v a ∈ slab ↔ octantCube v o ∈ slab)
  · exact ⟨o, he, .refl, .refl, seesOneSign_split_of_constant hconst h,
      fun o' ho' _ => (hsec ho' (hconst o' ho')).symm⟩
  push Not at hconst
  obtain ⟨d, hd, hdne⟩ := hconst
  have hdne' : decide (octantCube v d ∈ slab) ≠ decide (octantCube v o ∈ slab) := fun e => by
    have key : ∀ {A B : Prop}, (A ↔ B) → ¬(A ∧ ¬B ∨ ¬A ∧ B) := fun {A B} e => by simp [e]
    exact key (decide_eq_decide.1 e) hdne
  -- a new square between the two colours
  obtain ⟨x, q, hx, hxn, hxe, hxc⟩ := htame.exists_isExposed hsplit hd hdne'
  obtain ⟨hxo, hxcol⟩ := hsplit.sameSector hx
  simp only [ne_eq, decide_eq_decide] at hxc hxcol
  have hyo := hxo.trans (SameSector.flip hxn)
  rw [seesOneSign_layout_iff] at h
  obtain ⟨b, hb⟩ := h
  -- the side of the new square with the old sign
  obtain ⟨c, hco, hcn, hce, hcb, hc⟩ : ∃ c, SameSector old v o c ∧ ¬IsExposed old v c q ∧
      IsExposed L'.sheets v c q ∧ L'.faceSign v c q = b ∧
      ¬(octantCube v (c.flip q) ∈ slab ↔ octantCube v c ∈ slab) := by
    by_cases hxb : L'.faceSign v x q = b
    · exact ⟨x, hxo, hxn, hxe, hxb, by rwa [hxcol]⟩
    · refine ⟨x.flip q, hyo, fun h => hxn (isExposed_flip_iff.1 h),
        isExposed_flip_iff.2 hxe, ?_,
        fun e => hxc (by rw [Octant.flip_flip] at e; exact e.symm.trans hxcol)⟩
      rw [faceSign_flip]
      exact (Bool.eq_not_of_ne (Ne.symm hxb)).symm
  obtain ⟨o₁, he₁, hsign, hs₁, hs₁', hcol⟩ := exists_sameFace hM hline he hco
  have hce' : SameSector L'.sheets v c o₁ := hsec (hco.symm.trans hs₁) hcol
  refine ⟨o₁, he₁, hs₁, hs₁', ?_, fun o' ho' ho'one => ?_⟩
  · obtain ⟨w, hw⟩ := exists_isNegFace_split (above := above) v c hside
    have hnewsign : ∀ a r, SameSector L'.sheets v c a → ¬IsExposed old v a r →
        IsExposed L'.sheets v a r → L'.faceSign v a r = w := fun a r ha hn he => by
      have := hw a r ha hn he
      rw [IsNegFace, and_iff_right he] at this
      rw [faceSign]
      revert this
      generalize a.side r = x, L'.neg (octantFace v a r) = y
      cases x <;> cases y <;> cases w <;> simp
    have hwb : w = b := (hnewsign c q .refl hcn hce).symm.trans hcb
    rw [seesOneSign_layout_iff]
    refine ⟨b, fun a r ha her => ?_⟩
    have ha' := hce'.trans ha
    by_cases hn : IsExposed old v a r
    · rw [faceSign_split_of_mem hn]
      exact hb a r (hs₁.trans (hsplit.sameSector ha).1) hn
    · exact (hnewsign a r ha' hn her).trans hwb
  · by_contra hne
    -- the other colour sees a new square with the other sign
    have hcol' : octantCube v o' ∈ slab ↔ octantCube v (c.flip q) ∈ slab := by
      have key : ∀ {A B C D : Prop}, ¬(A ↔ B) → (A ↔ C) → ¬(D ↔ C) → (B ↔ D) := fun {A B C D} => by
        by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;>
          simp [hA, hB, hC, hD]
      exact key (fun e => hne (hsec (ho'.symm.trans hs₁) e)) hcol hc
    rw [seesOneSign_layout_iff] at ho'one
    obtain ⟨b', hb'⟩ := ho'one
    have hnew := hb' (c.flip q) q
      (hsec ((ho'.symm.trans hco).trans (SameSector.flip hcn)) hcol'.symm)
      (isExposed_flip_iff.2 hce)
    obtain ⟨a', hea', hsa', hoa', -, hca'⟩ := exists_sameFace hM hline he ho'
    have hold' := hb' a' p (hsec (ho'.symm.trans hoa') hca') ((hsplit a' p).2 (.inl hea'))
    rw [faceSign_flip, hcb] at hnew
    rw [faceSign_split_of_mem hea', hsa', hb o p .refl he] at hold'
    rw [← hold'] at hnew
    cases b <;> simp at hnew

open Classical in
/-- **At a new square off the curve there is a sole free square.** -/
theorem exists_isSoleFreeAt_split (hM : 0 < M) (hacute : IsAcuteAt (L.refined M).sheets v)
    (hslab : ∀ c ∈ slab, SameRegion (L.refined M).sheets c₁ c) (hc₁ : c₁ ∉ K)
    (h : (L.refined M).IsSampledAt K S next)
    (hunate : ∀ o, ∃ P : Set Vertex, IsUnateAt P v ∧ ∀ a,
      SameSector (L.refined M).sheets v o a → (octantCube v a ∈ slab ↔ octantCube v a ∈ P))
    (hside : ∀ a b c, SameSector (L.refined M).sheets v c a →
      SameSector (L.refined M).sheets v c b → octantCube v c ∈ slab → octantCube v a ∉ slab →
        octantCube v b ∉ slab → above (octantCube v a) = above (octantCube v b))
    (hline : ∀ o e a p q, IsExposed (L.refined M).sheets v o e →
      SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
        ¬IsExposed (L.refined M).sheets v a p →
          (octantCube v (a.flip p) ∈ slab ↔ octantCube v a ∈ slab))
    {n : (L.split M slab above).squares} (hv : v ∈ squareVertices (n : Square)) (hvS : v ∉ S) :
    ∃ r : (L.split M slab above).squares,
      IsSoleFreeAt (fun t : (L.split M slab above).squares => (t : Square))
        (fun t => (L.split M slab above).orientation t) r v := by
  set old := (L.refined M).sheets with hold
  have hsplit : IsSplitAt old (L.split M slab above).sheets v
      fun o => decide (octantCube v o ∈ slab) :=
    isSplitAt_split L M slab above v
  have htame := isTameColouring_split hM hacute hunate hline
  have hsec : ∀ {x y}, SameSector old v x y →
      (octantCube v y ∈ slab ↔ octantCube v x ∈ slab) →
      SameSector (L.split M slab above).sheets v x y :=
    fun hs hc => (htame.sameSector_iff hsplit).2 ⟨hs, decide_eq_decide.2 hc⟩
  have hr : Set.range (fun t : (L.split M slab above).squares => (t : Square)) =
      (L.split M slab above).sheets := Subtype.range_coe
  by_cases hex : ∃ a p, IsExposed old v a p
  swap
  · -- no old square at the vertex: the two colours
    push Not at hex
    have hall : ∀ x y, SameSector old v x y := fun x =>
      sameSector_of_forall_not fun a p _ => hex a p
    obtain ⟨o, ho, -, -⟩ :=
      exists_octantFace_eq (mem_squareVertices.1 hv) true
    have hoe : IsExposed (L.split M slab above).sheets v o (n : Square).plane :=
      show octantFace v o _ ∈ (L.split M slab above).sheets from ho.symm ▸ n.2
    have hne := ((hsplit o _).1 hoe).resolve_left (hex _ _)
    simp only [ne_eq, decide_eq_decide] at hne
    have hone : ∀ x, SeesOneSign (fun t : (L.split M slab above).squares => (t : Square))
        (fun t => (L.split M slab above).orientation t) v x := fun x => by
      obtain ⟨w, hw⟩ := exists_isNegFace_split (above := above) v x hside
      rw [seesOneSign_layout_iff]
      refine ⟨w, fun a p ha he => ?_⟩
      have := hw a p ha (hex a p) he
      rw [IsNegFace, and_iff_right he] at this
      rw [faceSign]
      revert this
      generalize a.side p = x, (L.split M slab above).neg (octantFace v a p) = y
      cases x <;> cases y <;> cases w <;> simp
    refine ⟨n, o, (n : Square).plane, ho.symm, hone _, hone _, fun o' _ => ?_⟩
    rw [hr]
    by_cases hcol : octantCube v o ∈ slab ↔ octantCube v o' ∈ slab
    · exact .inl (hsec (hall _ _) hcol)
    · have key : ∀ {A B C : Prop}, ¬(C ↔ A) → ¬(A ↔ B) → (C ↔ B) := fun {A B C} => by
        by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp [hA, hB, hC]
      exact .inr (hsec (hall _ _) (key hne hcol))
  obtain ⟨a₀, p₀, he₀⟩ := hex
  obtain ⟨r₀, o, p, hro, h₁, h₂, h₃⟩ :=
    h.free ⟨octantFace v a₀ p₀, he₀⟩ v (mem_squareVertices.2 (vertex_octantFace v a₀ p₀)) hvS
  have hr₀ : Set.range (fun t : (L.refined M).squares => (t : Square)) = old := Subtype.range_coe
  rw [hr₀] at h₃
  have hop : IsExposed old v o p := by
    change octantFace v o p ∈ old
    rw [← hro]
    exact r₀.2
  -- one of the two sectors is off the region
  obtain ⟨o, hop, h₁, h₂, h₃, hconst⟩ : ∃ o, IsExposed old v o p ∧
      SeesOneSign (fun t : (L.refined M).squares => (t : Square))
        (fun t => (L.refined M).orientation t) v o ∧
      SeesOneSign (fun t : (L.refined M).squares => (t : Square))
        (fun t => (L.refined M).orientation t) v (o.flip p) ∧
      (∀ o', SeesOneSign (fun t : (L.refined M).squares => (t : Square))
        (fun t => (L.refined M).orientation t) v o' →
          SameSector old v o' o ∨ SameSector old v o' (o.flip p)) ∧
      ∀ a, SameSector old v (o.flip p) a →
        (octantCube v a ∈ slab ↔ octantCube v (o.flip p) ∈ slab) := by
    obtain ⟨up, hup⟩ := h.side ⟨octantFace v o p, hop⟩
    have hoff : ∀ x, octantCube v x ∈ K → ∀ a, SameSector old v x a →
        (octantCube v a ∈ slab ↔ octantCube v x ∈ slab) := fun x hx a ha => by
      have hnot : ∀ b, SameSector old v x b → octantCube v b ∉ slab := fun b hb hbs =>
        hc₁ (h.regions _ _ (hb.sameRegion.trans (hslab _ hbs).symm) hx)
      exact iff_of_false (hnot a ha) (hnot x .refl)
    by_cases hside' : up = o.side p
    · refine ⟨o.flip p, isExposed_flip_iff.2 hop, h₂, by rwa [Octant.flip_flip],
        fun o' ho' => by rw [Octant.flip_flip]; exact (h₃ o' ho').symm, ?_⟩
      rw [Octant.flip_flip]
      subst hside'
      exact hoff o (cubeOn_octantFace v o p ▸ hup)
    · refine ⟨o, hop, h₁, h₂, h₃, hoff _ ?_⟩
      rw [show up = !o.side p from Bool.eq_not_of_ne hside', cubeOn_octantFace_not] at hup
      exact hup
  obtain ⟨o₁, he₁, hs₁, hs₁', hone₁, huniq⟩ :=
    exists_seesOneSign_split (above := above) hM hacute hunate hside hline hop h₁
  have hkeep : ∀ x, SameSector old v (o.flip p) x →
      SeesOneSign (fun t : (L.split M slab above).squares => (t : Square))
        (fun t => (L.split M slab above).orientation t) v x := by
    intro x hx
    refine seesOneSign_split_of_constant
      (fun a ha => (hconst a (hx.trans ha)).trans (hconst x hx).symm) ?_
    rw [seesOneSign_layout_iff] at h₂ ⊢
    exact h₂.imp fun b hb a r ha her => hb a r (hx.trans ha) her
  refine ⟨⟨octantFace v o₁ p, (hsplit o₁ p).2 (.inl he₁)⟩, o₁, p, rfl, hone₁, hkeep _ hs₁',
    fun o' ho' => ?_⟩
  rw [hr]
  rcases h₃ o' (seesOneSign_of_split hM hacute hunate hline ho') with hs | hs
  · exact .inl (huniq o' hs.symm ho')
  · exact .inr (hsec (hs.trans hs₁') ((hconst _ hs₁').trans (hconst _ hs.symm).symm))

/-- **On the curve every sector of the split sees both signs.** -/
theorem not_seesOneSign_split (hM : 0 < M) (hacute : IsAcuteAt (L.refined M).sheets v)
    (h : (L.refined M).IsSampledAt K S next)
    (hunate : ∀ o, ∃ P : Set Vertex, IsUnateAt P v ∧ ∀ a,
      SameSector (L.refined M).sheets v o a → (octantCube v a ∈ slab ↔ octantCube v a ∈ P))
    (hline : ∀ o e a p q, IsExposed (L.refined M).sheets v o e →
      SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
        ¬IsExposed (L.refined M).sheets v a p →
          (octantCube v (a.flip p) ∈ slab ↔ octantCube v a ∈ slab))
    (hvS : v ∈ S) (o : Octant) :
    ¬SeesOneSign (fun t : (L.split M slab above).squares => (t : Square))
      (fun t => (L.split M slab above).orientation t) v o := by
  intro hone
  have hold := seesOneSign_of_split hM hacute hunate hline hone
  obtain ⟨a, p, ha, he⟩ : ∃ a p, SameSector (L.refined M).sheets v o a ∧
      IsExposed (L.refined M).sheets v a p := by
    by_contra hno
    push Not at hno
    have hc : curveChain S next v (next v) ≠ 0 := by
      simp [curveChain, hvS, h.curve.not_back v hvS]
    obtain ⟨t, -, -, -, ht, -⟩ := h.knot v (next v) hc
    obtain ⟨a, e, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1
      (mem_squareVertices_of_boundary_ne_zero (s := (t : Square)) (u := v) (v := next v) fun e =>
        ht.trans_ne hc (by simp [edgeValue, edgeSign, e]))) true
    exact hno a _ (sameSector_of_forall_not hno a)
      (show octantFace v a _ ∈ (L.refined M).sheets from e.symm ▸ t.2)
  refine h.onCurve v hvS a p he ?_
  rw [seesOneSign_layout_iff] at hold ⊢
  exact hold.imp fun b hb x r hx her => hb x r (ha.trans hx) her

open Classical in
/-- **A split is an insertion** with the slab closed, if the slab is admissible as for regularity
and off the curve, and the entries hold. -/
theorem isSampledInsertion_split_of_zone (hM : 0 < M) (hL : L.IsRegular)
    (hslab : ∀ c ∈ slab, SameRegion (L.refined M).sheets c₁ c) (hc₁ : c₁ ∉ K)
    (h : (L.refined M).IsSampledAt K S next)
    (hunate : ∀ v o, ∃ P : Set Vertex, IsUnateAt P v ∧ ∀ a,
      SameSector (L.refined M).sheets v o a → (octantCube v a ∈ slab ↔ octantCube v a ∈ P))
    (hside : ∀ v a b c, SameSector (L.refined M).sheets v c a →
      SameSector (L.refined M).sheets v c b → octantCube v c ∈ slab → octantCube v a ∉ slab →
        octantCube v b ∉ slab → above (octantCube v a) = above (octantCube v b))
    (hline : ∀ v o e a p q, IsExposed (L.refined M).sheets v o e →
      SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
        ¬IsExposed (L.refined M).sheets v a p →
          (octantCube v (a.flip p) ∈ slab ↔ octantCube v a ∈ slab))
    (hzone : ∀ t : (L.split M slab above).squares, (L.refined M).Touches c₁ (t : Square) →
      (L.refined M).IsEnteredWithin (L.split M slab above) S next c₁ t) :
    (L.refined M).IsSampledInsertion (L.split M slab above) S next c₁ ↑slab :=
  have hacute := (hL.refine hM (mem_refined hM) fun _ _ _ hs => (refined_keep hM hs).1).acute
  isSampledInsertion_split hM hslab hc₁ h hunate hside hline
    (fun _ _ v hv hvS =>
      exists_isSoleFreeAt_split hM (hacute v) hslab hc₁ h (hunate v) (hside v) (hline v) hv hvS)
    (fun _ _ v _ hvS o _ _ => not_seesOneSign_split hM (hacute v) h (hunate v) (hline v) hvS o)
    hzone

end Layout

end FloerLinks.Lattice
