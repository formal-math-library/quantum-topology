/-
Lemmas only: checking colourings at a vertex, and moving them by symmetries of the octants.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.StackColouring

/-!
# Checking stacks of colours

Whether a colouring of the eight octants is one of a stack is a finite check
(`FloerLinks.Detection.StackCheck`), and it does not change under a bijection of the octants
that takes axes to axes (`FloerLinks.Detection.IsAxisChange`).  So patterns are checked in
coordinates of their own.
-/

open Grid.Cubical Relation

namespace FloerLinks.Detection

/-- The three axes. -/
def planeList : List Plane := [Plane.xy, Plane.xz, Plane.yz]

/-- Every axis is listed. -/
theorem mem_planeList (p : Plane) : p ∈ planeList := by cases p <;> simp [planeList]

/-- The eight octants. -/
def octantList : List Lattice.Octant :=
  [false, true].flatMap fun i => [false, true].flatMap fun j => [(i, j, false), (i, j, true)]

/-- Every octant is listed. -/
theorem mem_octantList (o : Lattice.Octant) : o ∈ octantList := by
  obtain ⟨i, j, k⟩ := o
  cases i <;> cases j <;> cases k <;> decide

/-- One step outwards among the octants of the colour `c`. -/
def growClass (col : Lattice.Octant → Fin 3) (c : Fin 3) (L : List Lattice.Octant) :
    List Lattice.Octant :=
  octantList.filter fun o => col o == c && (L.contains o || planeList.any fun p =>
    L.contains (o.flip p))

/-- The views of one part. -/
def partViews (col : Lattice.Octant → Fin 3) (P : Fin 3) : List (Lattice.Octant × Plane) :=
  Lattice.allFaces.filter fun b => decide (IsShown col b ∧ viewPart col b = P)

/-- One step outwards among the views of one part. -/
def growPart (col : Lattice.Octant → Fin 3) (P : Fin 3) (L : List (Lattice.Octant × Plane)) :
    List (Lattice.Octant × Plane) :=
  (partViews col P).filter fun b => L.contains b || L.any fun a => Lattice.sharesEdge a b

/-- The colour is plain, as a check on the listed views. -/
def PlainCheck (col : Lattice.Octant → Fin 3) (c : Fin 3) : Prop :=
  (∀ b ∈ Lattice.allFaces, col b.1 = c → ¬ col (b.1.flip b.2) < c) ∨
    ∀ b ∈ Lattice.allFaces, col b.1 = c → ¬ c < col (b.1.flip b.2)

instance (col : Lattice.Octant → Fin 3) (c : Fin 3) : Decidable (PlainCheck col c) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The check of a stack of colours. -/
structure StackCheck (col : Lattice.Octant → Fin 3) : Prop where
  /-- Every colour is grown from one octant. -/
  connected : ∀ c, ∀ a ∈ (octantList.filter fun o => col o == c).take 1, ∀ o ∈ octantList,
    col o = c → o ∈ (growClass col c)^[4] [a]
  /-- A colour is shown from one side of each axis. -/
  acute : ∀ p ∈ planeList, ∀ o ∈ octantList, ∀ o' ∈ octantList, o.side p = true →
    o'.side p = false → col o = col o' → ¬ (IsShown col (o, p) ∧ IsShown col (o', p))
  /-- No edge has four changes of colour. -/
  unpinched : ∀ f ∈ planeList, ∀ g ∈ planeList, ∀ o ∈ octantList,
    ¬ (f ≠ g ∧ IsShown col (o, f) ∧ IsShown col (o.flip f, g) ∧ IsShown col (o.flip g, f) ∧
      IsShown col (o, g))
  /-- The plain colours are those of one face. -/
  plain : (∀ b ∈ Lattice.allFaces, ¬ IsShown col b) ∨ ∃ a ∈ Lattice.allFaces, IsShown col a ∧
    ∀ o ∈ octantList, PlainCheck col (col o) ↔ col o = col a.1 ∨ col o = col (a.1.flip a.2)
  /-- Every part is grown from one view. -/
  linked : ∀ P, ∀ a ∈ (partViews col P).take 1, ∀ b ∈ partViews col P,
    b ∈ (growPart col P)^[6] [a]

instance (col : Lattice.Octant → Fin 3) : Decidable (StackCheck col) :=
  @decidable_of_iff _ (_ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩
    (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
      (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance))))

variable {col : Lattice.Octant → Fin 3}

/-- Part steps go both ways. -/
theorem PartStep.symm {a b : Lattice.Octant × Plane} (h : PartStep col a b) : PartStep col b a :=
  let ⟨ha, hb, hP, r, hra, hrb, hs⟩ := h
  ⟨hb, ha, hP.symm, r, hrb, hra, hs.symm⟩

/-- Colour steps go both ways. -/
theorem ColourStep.symm {o o' : Lattice.Octant} (h : ColourStep col o o') : ColourStep col o' o :=
  let ⟨p, e, hc⟩ := h
  ⟨p, by rw [e, Lattice.Octant.flip_flip], hc.symm⟩

/-- **A checked colouring is a stack.** -/
theorem StackCheck.isStackColouring (h : StackCheck col) : IsStackColouring col := by
  refine ⟨fun o o' he => ?_, fun o o' p he h₁ h₂ => ?_, fun o f g => ?_, fun b hb => ?_,
    fun a b ha hb hP => ?_⟩
  · obtain ⟨a, ha⟩ : ∃ a, a ∈ (octantList.filter fun x => col x == col o).take 1 := by
      cases hf : octantList.filter fun x => col x == col o with
      | nil => simpa using List.filter_eq_nil_iff.1 hf o (mem_octantList o)
      | cons a l => exact ⟨a, by simp⟩
    have hca : col a = col o := by
      simpa using (List.mem_filter.1 (List.mem_of_mem_take ha)).2
    suffices hgrow : ∀ n x, x ∈ (growClass col (col o))^[n] [a] →
        col x = col o ∧ ReflTransGen (ColourStep col) a x from
      (ReflTransGen.mono (fun _ _ h => h.symm) _ _
        (hgrow 4 o (h.connected _ a ha o (mem_octantList o) rfl)).2.swap).trans
        (hgrow 4 o' (h.connected _ a ha o' (mem_octantList o') he.symm)).2
    intro n
    induction n with
    | zero => intro x hx; rw [List.mem_singleton.1 hx]; exact ⟨hca, .refl⟩
    | succ n ih =>
      intro b hb
      rw [Function.iterate_succ_apply'] at hb
      simp only [growClass, List.mem_filter, Bool.or_eq_true, List.contains_iff_mem,
        List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
      rcases hb.2.2 with hb' | ⟨p, -, hp⟩
      · exact ih b hb'
      · obtain ⟨hc', hs⟩ := ih _ hp
        exact ⟨hb.2.1, hs.tail ⟨p, (Lattice.Octant.flip_flip b p).symm, hb.2.1.trans hc'.symm⟩⟩
  · by_contra hne
    wlog ho : o.side p = true generalizing o o'
    · exact this o' o he.symm h₂ h₁ (Ne.symm hne) (by
        revert hne ho; cases o.side p <;> cases o'.side p <;> simp)
    exact h.acute p (mem_planeList p) o (mem_octantList o) o' (mem_octantList o') ho
      (by simpa [ho] using hne) he ⟨h₁, h₂⟩
  · intro hfg h₁ h₂ h₃
    by_contra h₄
    refine h.unpinched f (mem_planeList f) g (mem_planeList g) o (mem_octantList o)
      ⟨hfg, h₁, h₂, ?_, Ne.symm h₄⟩
    have hcomm : (o.flip f).flip g = (o.flip g).flip f := by
      obtain ⟨x, y, z⟩ := o
      cases f <;> cases g <;> simp [Lattice.Octant.flip]
    rw [hcomm] at h₃
    exact Ne.symm h₃
  · rcases h.plain with hno | ⟨a, -, ha, hall⟩
    · exact absurd hb (hno b (Lattice.mem_allFaces b))
    · refine ⟨a, ha, fun o => ?_⟩
      rw [← hall o (mem_octantList o)]
      simp [IsPlainColour, PlainCheck, Lattice.mem_allFaces]
  · have hmem : ∀ x, IsShown col x → viewPart col x = viewPart col a →
        x ∈ partViews col (viewPart col a) :=
      fun x hx hxP => List.mem_filter.2 ⟨Lattice.mem_allFaces x, by simp [hx, hxP]⟩
    obtain ⟨c, hc⟩ : ∃ c, c ∈ (partViews col (viewPart col a)).take 1 := by
      cases hf : partViews col (viewPart col a) with
      | nil => simpa [hf] using hmem a ha rfl
      | cons c l => exact ⟨c, by simp⟩
    have hfilter : ∀ x ∈ partViews col (viewPart col a),
        IsShown col x ∧ viewPart col x = viewPart col a := fun x hx => by
      simpa using (List.mem_filter.1 hx).2
    have hcs := hfilter c (List.mem_of_mem_take hc)
    suffices hgrow : ∀ n x, x ∈ (growPart col (viewPart col a))^[n] [c] →
        (IsShown col x ∧ viewPart col x = viewPart col a) ∧ ReflTransGen (PartStep col) c x from
      (ReflTransGen.mono (fun _ _ h => h.symm) _ _
        (hgrow 6 a (h.linked _ c hc a (hmem a ha rfl))).2.swap).trans
        (hgrow 6 b (h.linked _ c hc b (hmem b hb hP.symm))).2
    intro n
    induction n with
    | zero => intro x hx; rw [List.mem_singleton.1 hx]; exact ⟨hcs, .refl⟩
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply', growPart, List.mem_filter] at hx
      simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at hx
      rcases hx.2 with hx' | ⟨y, hy, hm⟩
      · exact ih x hx'
      · obtain ⟨hys, hsteps⟩ := ih y hy
        obtain ⟨r, -, hr⟩ := List.any_eq_true.1 hm
        simp only [Bool.and_eq_true, decide_eq_true_eq, ne_eq, beq_iff_eq] at hr
        have hxs := hfilter x hx.1
        exact ⟨hxs, hsteps.tail
          ⟨hys.1, hxs.1, hys.2.trans hxs.2.symm, r, Ne.symm hr.1.1, Ne.symm hr.1.2, hr.2⟩⟩

/-- A bijection of the octants that takes axes to axes, each side to a fixed one. -/
structure IsAxisChange (ψ : Lattice.Octant → Lattice.Octant) (π : Plane → Plane) : Prop where
  /-- Octants go to different octants. -/
  bijective : Function.Bijective ψ
  /-- Axes go to different axes. -/
  bijectiveAxis : Function.Bijective π
  /-- Steps go to steps. -/
  flip : ∀ o p, ψ (o.flip p) = (ψ o).flip (π p)
  /-- Sides go to sides. -/
  side : ∀ o o' p, (ψ o).side (π p) = (ψ o').side (π p) ↔ o.side p = o'.side p

variable {ψ : Lattice.Octant → Lattice.Octant} {π : Plane → Plane}
  {g : Lattice.Octant → Fin 3}

/-- Shown faces go to shown faces. -/
theorem IsAxisChange.isShown_iff (h : IsAxisChange ψ π) (o : Lattice.Octant) (p : Plane) :
    IsShown (g ∘ ψ) (o, p) ↔ IsShown g (ψ o, π p) := by
  simp [IsShown, h.flip]

/-- Parts are kept. -/
theorem IsAxisChange.viewPart_eq (h : IsAxisChange ψ π) (o : Lattice.Octant) (p : Plane) :
    viewPart (g ∘ ψ) (o, p) = viewPart g (ψ o, π p) := by
  simp [viewPart, h.flip]

/-- Plain colours are kept. -/
theorem IsAxisChange.isPlainColour_iff (h : IsAxisChange ψ π) (c : Fin 3) :
    IsPlainColour (g ∘ ψ) c ↔ IsPlainColour g c := by
  have hall : ∀ P : Fin 3 → Fin 3 → Prop,
      (∀ b : Lattice.Octant × Plane, P ((g ∘ ψ) b.1) ((g ∘ ψ) (b.1.flip b.2))) ↔
        ∀ b : Lattice.Octant × Plane, P (g b.1) (g (b.1.flip b.2)) := by
    refine fun P => ⟨fun H b => ?_, fun H b => ?_⟩
    · obtain ⟨o, ho⟩ := h.bijective.2 b.1
      obtain ⟨p, hp⟩ := h.bijectiveAxis.2 b.2
      simpa [h.flip, ho, hp] using H (o, p)
    · simpa [h.flip] using H (ψ b.1, π b.2)
  exact or_congr (hall fun x y => x = c → ¬ y < c) (hall fun x y => x = c → ¬ c < y)

/-- Free parts are kept. -/
theorem IsAxisChange.isFreePart_iff (h : IsAxisChange ψ π) (P : Fin 3) :
    IsFreePart (g ∘ ψ) P ↔ IsFreePart g P := by
  constructor
  · rintro ⟨⟨o, p⟩, hs, h₁, h₂, hP⟩
    refine ⟨(ψ o, π p), (h.isShown_iff o p).1 hs, (h.isPlainColour_iff _).1 h₁, ?_,
      (h.viewPart_eq o p).symm.trans hP⟩
    simpa [h.flip] using (h.isPlainColour_iff _).1 h₂
  · rintro ⟨⟨o', p'⟩, hs, h₁, h₂, hP⟩
    obtain ⟨o, rfl⟩ := h.bijective.2 o'
    obtain ⟨p, rfl⟩ := h.bijectiveAxis.2 p'
    exact ⟨(o, p), (h.isShown_iff o p).2 hs, (h.isPlainColour_iff _).2 h₁,
      (h.isPlainColour_iff _).2 (by simpa [h.flip] using h₂), (h.viewPart_eq o p).trans hP⟩

/-- **Stacks of colours are kept.** -/
theorem IsAxisChange.isStackColouring (h : IsAxisChange ψ π) (hg : IsStackColouring g) :
    IsStackColouring (g ∘ ψ) := by
  refine ⟨fun o o' he => ?_, fun o o' p he h₁ h₂ => ?_, fun o f g' hfg => ?_, fun b hb => ?_,
    fun a b ha hb hP => ?_⟩
  · suffices ∀ x, ReflTransGen (ColourStep g) (ψ o) x → ∀ y, ψ y = x →
        ReflTransGen (ColourStep (g ∘ ψ)) o y from this _ (hg.connected _ _ he) o' rfl
    intro x hx
    induction hx with
    | refl => intro y hy; rw [h.bijective.1 hy]
    | @tail c d _ hcd ih =>
      intro y hy
      obtain ⟨q, e, hc⟩ := hcd
      obtain ⟨c', rfl⟩ := h.bijective.2 c
      obtain ⟨p, rfl⟩ := h.bijectiveAxis.2 q
      exact (ih c' rfl).tail ⟨p, h.bijective.1 (by rw [hy, h.flip, e]),
        by simpa [hy] using hc⟩
  · exact (h.side o o' p).1 (hg.acute _ _ _ he ((h.isShown_iff o p).1 h₁)
      ((h.isShown_iff o' p).1 h₂))
  · simp only [Function.comp_apply, h.flip]
    exact hg.unpinched _ _ _ fun e => hfg (h.bijectiveAxis.1 e)
  · obtain ⟨⟨o', p'⟩, hs, hall⟩ := hg.plain _ ((h.isShown_iff b.1 b.2).1 hb)
    obtain ⟨o, rfl⟩ := h.bijective.2 o'
    obtain ⟨p, rfl⟩ := h.bijectiveAxis.2 p'
    refine ⟨(o, p), (h.isShown_iff o p).2 hs, fun x => ?_⟩
    rw [h.isPlainColour_iff]
    simpa [h.flip] using hall (ψ x)
  · suffices ∀ x, ReflTransGen (PartStep g) (ψ a.1, π a.2) x → ∀ o p, (ψ o, π p) = x →
        ReflTransGen (PartStep (g ∘ ψ)) a (o, p) from
      this _ (hg.linked _ _ ((h.isShown_iff a.1 a.2).1 ha) ((h.isShown_iff b.1 b.2).1 hb)
        (by rw [← h.viewPart_eq, ← h.viewPart_eq]; exact hP)) b.1 b.2 rfl
    intro x hx
    induction hx with
    | refl =>
      intro o p e
      rw [Prod.mk.injEq] at e
      rw [h.bijective.1 e.1, h.bijectiveAxis.1 e.2]
    | @tail c d _ hcd ih =>
      intro o p e
      obtain ⟨hc, hd, hP', r, hrc, hrd, hs⟩ := hcd
      obtain ⟨c₁, hc₁⟩ := h.bijective.2 c.1
      obtain ⟨c₂, hc₂⟩ := h.bijectiveAxis.2 c.2
      obtain ⟨r₀, rfl⟩ := h.bijectiveAxis.2 r
      refine (ih c₁ c₂ (by rw [hc₁, hc₂])).tail ⟨(h.isShown_iff _ _).2 (by rwa [hc₁, hc₂]),
        (h.isShown_iff o p).2 (e ▸ hd),
        by rw [h.viewPart_eq, h.viewPart_eq, hc₁, hc₂, e]; exact hP', r₀,
        fun e' => hrc (by rw [e']; exact hc₂), fun e' => hrd (by rw [← e, e']), ?_⟩
      refine (h.side c₁ o r₀).1 ?_
      rw [hc₁, hs, ← e]

end FloerLinks.Detection
