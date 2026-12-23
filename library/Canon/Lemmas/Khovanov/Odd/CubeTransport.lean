/-
Changes of points of the odd cube of circles.
-/
import Canon.Lemmas.Khovanov.Odd.CircleCube

/-!
# Changes of points

Two cubes of circles on different finite sets of points are compared when the points of one
correspond to points of the other with the same circles and every circle is met.  The comparison
passes through the disjoint union of the two sets: a cube and its restriction to a set of points
that meets every circle are identified by `KhovanovOdd.pointCollapse`, exactly along every edge.

## Main results

* `KhovanovOdd.nonempty_homologyEquiv_of_collapse`: restriction to points meeting every circle.
* `KhovanovOdd.nonempty_homologyEquiv_of_cover`: two sets of points with the same circles.
-/

namespace KhovanovOdd

open Function KhovanovB

variable {R ι' : Type*} [CommRing R] [DecidableEq ι'] [Fintype ι']

/-- The pieces only depend on which points lie on one circle. -/
theorem pointPiece_congr {X A B : Type*} [Fintype X] [DecidableEq X] [Fintype A] [Fintype B]
    {f : X → A} {g : X → B} (hf : Surjective f) (hg : Surjective g)
    (h : ∀ x y, f x = f y ↔ g x = g y) (n j : ℤ) :
    pointPiece R f n j = pointPiece R g n j := by
  have e : Fintype.card A = Fintype.card B := by
    refine Fintype.card_congr (Equiv.ofBijective (fun a => g (surjInv hf a)) ⟨fun a a' e => ?_,
      fun b => ?_⟩)
    · have := (h _ _).2 e
      rwa [surjInv_eq hf, surjInv_eq hf] at this
    · obtain ⟨x, rfl⟩ := hg b
      exact ⟨f x, (h _ _).1 (surjInv_eq hf _)⟩
  rw [pointPiece, pointPiece, pointSpace_congr h, e]

section Collapse

variable {Z Y : Type*} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
  {CZ : (ι' → Bool) → Type*} [∀ s, DecidableEq (CZ s)] {CY : (ι' → Bool) → Type*}
  [∀ s, DecidableEq (CY s)] {circZ : ∀ s, Z → CZ s} {circY : ∀ s, Y → CY s} {pZ qZ : ι' → Z}
  {pY qY : ι' → Y} {ε : (ι' → Bool) → ι' → ℤˣ} {i : Y → Z} {g : (ι' → Bool) → Z → Y}

/-- The hypotheses of a change of points: `i` includes the points, `g` projects along the
circles of every state, the circles agree and so do the circles of the marks. -/
structure IsPointChange (circZ : ∀ s, Z → CZ s) (pZ qZ : ι' → Z) (circY : ∀ s, Y → CY s)
    (pY qY : ι' → Y) (i : Y → Z) (g : (ι' → Bool) → Z → Y) : Prop where
  left_inv : ∀ s y, g s (i y) = y
  along : ∀ s z, circZ s (i (g s z)) = circZ s z
  iff : ∀ s y y', circZ s (i y) = circZ s (i y') ↔ circY s y = circY s y'
  fst : ∀ s c, circZ s (pZ c) = circZ s (i (pY c))
  snd : ∀ s c, circZ s (qZ c) = circZ s (i (qY c))

omit [Fintype ι'] in
/-- An edge passes the change of points exactly. -/
theorem IsPointChange.pointEdge_collapse (h : IsPointChange circZ pZ qZ circY pY qY i g)
    (hP : IsPointCube circZ pZ qZ) {s : ι' → Bool} {c : ι'} (hc : s c = false)
    {ξ : ExteriorAlgebra R (Y → R)} (hξ : ξ ∈ pointSpace R (circY s)) :
    pointEdge R circZ pZ qZ s c (pointCollapse R i (g s) ξ) =
      pointCollapse R i (g (update s c true)) (pointEdge R circY pY qY s c ξ) := by
  rw [pointEdge_pointCollapse (h.left_inv s) (h.along s) (h.iff s) (h.fst s c) (h.snd s c) hξ]
  by_cases he : circY s (pY c) = circY s (qY c)
  · have hz : circZ s (pZ c) = circZ s (qZ c) := by rw [h.fst, h.snd, h.iff]; exact he
    have r := (hP s c hc).split hz
    rw [pointEdge_of_eq he]
    refine pointCollapse_congr (h.along s)
      (fun z => (r.2.2 _ _).2 (Or.inl (h.along _ z))) ?_
    rwa [pointSpace_congr (f := circZ s ∘ i) (g := circY s) (h.iff s)]
  · have hz : circZ s (pZ c) ≠ circZ s (qZ c) := by rw [h.fst, h.snd, ne_eq, h.iff]; exact he
    have r := (hP s c hc).merge hz
    refine pointCollapse_congr (fun z => (r.2.2 _ _).2 (Or.inl (h.along s z)))
      (h.along (update s c true)) ?_
    rw [pointSpace_congr (f := circZ (update s c true) ∘ i) (g := circY (update s c true))
      (h.iff _)]
    have hY : CubeCommutes.Refines (circY s) (circY (update s c true)) (pY c) (qY c) := by
      refine ⟨he, (h.iff _ _ _).1 ?_, fun u v => ?_⟩
      · rw [← h.fst, ← h.snd]
        exact r.2.1
      · rw [← h.iff, r.2.2, h.fst, h.snd, h.iff, h.iff, h.iff, h.iff, h.iff]
    rw [pointEdge_of_ne he]
    exact Refines.ι_mul_mem hY hξ

omit [Fintype ι'] in
/-- Signs that anticommute on the smaller set of points do so on the larger. -/
theorem IsPointChange.isOddSign (h : IsPointChange circZ pZ qZ circY pY qY i g)
    (hP : IsPointCube circZ pZ qZ) (hP' : IsPointCube circY pY qY)
    (hε : IsOddSign R circY pY qY ε) : IsOddSign R circZ pZ qZ ε := by
  intro v a b hab ha hb ω hω
  obtain ⟨ξ, hξ, rfl⟩ := (map_pointCollapse_pointSpace (h.left_inv v) (h.along v)).ge hω
  rw [SetLike.mem_coe, pointSpace_congr (f := circZ v ∘ i) (g := circY v) (h.iff v)] at hξ
  have ha' : update v b true a = false := by rw [update_of_ne hab, ha]
  have hb' : update v a true b = false := by rw [update_of_ne hab.symm, hb]
  rw [h.pointEdge_collapse hP ha hξ, h.pointEdge_collapse hP hb' (hP'.pointEdge_mem ha hξ),
    h.pointEdge_collapse hP hb hξ, h.pointEdge_collapse hP ha' (hP'.pointEdge_mem hb hξ),
    update_comm hab.symm true true v]
  have := congrArg (pointCollapse R i (g (update (update v a true) b true)))
    (hε v a b hab ha hb ξ hξ)
  rwa [map_add, map_zsmul, map_zsmul, map_zero] at this

variable [∀ s, Fintype (CZ s)] [∀ s, Fintype (CY s)]

/-- **A cube and its restriction to points that meet every circle have the same homology.** -/
theorem nonempty_homologyEquiv_of_collapse (h : IsPointChange circZ pZ qZ circY pY qY i g)
    (hP : IsPointCube circZ pZ qZ) (hs : ∀ s, Surjective (circZ s))
    (hε : IsOddSign R circZ pZ qZ ε) (hP' : IsPointCube circY pY qY)
    (hs' : ∀ s, Surjective (circY s)) (hε' : IsOddSign R circY pY qY ε) (d j : ℤ) :
    Nonempty ((circleCube hP' hs' hε' j).Homology d ≃ₗ[R] (circleCube hP hs hε j).Homology d) := by
  have hpiece : ∀ w : ι' → Bool,
      (pointPiece R (circY w) (ModCube.weight w) j).map (pointCollapse R i (g w)) =
        pointPiece R (circZ w) (ModCube.weight w) j := by
    intro w
    rw [← pointPiece_congr (f := circZ w ∘ i) (fun a => ?_) (hs' w) (h.iff w),
      map_pointCollapse_pointPiece (h.left_inv w) (h.along w)]
    obtain ⟨z, rfl⟩ := hs w a
    exact ⟨g w z, h.along w z⟩
  have := ModCube.nonempty_homologyEquiv_of_face (C := circleCube hP' hs' hε' j)
    (C' := circleCube hP hs hε j) (N := (circleCube hP' hs' hε' j).obj) (K := fun _ => ⊥)
    (fun _ => le_rfl) (ModCube.isStable_obj _) (fun _ => bot_le) (ModCube.RelAcyclic.refl _)
    (ModCube.RelAcyclic.refl _) id injective_id id injective_id (fun _ _ => rfl)
    (fun _ _ _ => rfl) 0 (fun w => (add_zero _).symm) (fun v hv => absurd ⟨v, rfl⟩ hv)
    (fun w c _ hc => absurd ⟨c, rfl⟩ hc) (fun w => pointCollapse R i (g w))
    (fun w x hx => (hpiece w).le ⟨x, hx, rfl⟩)
    (fun w y hy => by
      obtain ⟨x, hx, e⟩ := (hpiece w).ge hy
      exact ⟨x, hx, e⟩)
    (fun w x _ => by
      rw [Submodule.mem_bot, ← map_zero (pointCollapse R i (g w)),
        (pointCollapse_injective (h.left_inv w)).eq_iff])
    (fun w c hc x hx => by
      show pointCollapse R i (g (update w c true))
          ((((ε w c : ℤˣ) : ℤ) • pointEdge R circY pY qY w c) x) =
        (((ε w c : ℤˣ) : ℤ) • pointEdge R circZ pZ qZ w c) (pointCollapse R i (g w) x)
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul,
        h.pointEdge_collapse hP hc (Submodule.mem_inf.1 hx).1])
    d
  rwa [add_zero] at this

end Collapse

section Cover

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {CX : (ι' → Bool) → Type*} [∀ s, DecidableEq (CX s)] [∀ s, Fintype (CX s)]
  {CY : (ι' → Bool) → Type*} [∀ s, DecidableEq (CY s)] [∀ s, Fintype (CY s)]
  {circX : ∀ s, X → CX s} {circY : ∀ s, Y → CY s} {pX qX : ι' → X} {pY qY : ι' → Y}
  {ε : (ι' → Bool) → ι' → ℤˣ}

/-- **Two sets of points with the same circles give the same homology.** -/
theorem nonempty_homologyEquiv_of_cover (φ : Y → X)
    (hiff : ∀ s y y', circX s (φ y) = circX s (φ y') ↔ circY s y = circY s y')
    (hcover : ∀ s x, ∃ y, circX s x = circX s (φ y))
    (hp : ∀ s c, circX s (pX c) = circX s (φ (pY c)))
    (hq : ∀ s c, circX s (qX c) = circX s (φ (qY c)))
    (hP : IsPointCube circX pX qX) (hs : ∀ s, Surjective (circX s))
    (hε : IsOddSign R circX pX qX ε) (hP' : IsPointCube circY pY qY)
    (hs' : ∀ s, Surjective (circY s)) (hε' : IsOddSign R circY pY qY ε) (d j : ℤ) :
    Nonempty ((circleCube hP hs hε j).Homology d ≃ₗ[R] (circleCube hP' hs' hε' j).Homology d) := by
  choose ψ hψ using hcover
  let f : X ⊕ Y → X := Sum.elim id φ
  have hf : Surjective f := fun x => ⟨Sum.inl x, rfl⟩
  let circZ : ∀ s, X ⊕ Y → CX s := fun s => circX s ∘ f
  have hX : IsPointChange circZ (Sum.inl ∘ pX) (Sum.inl ∘ qX) circX pX qX Sum.inl fun _ => f :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hY : IsPointChange circZ (Sum.inl ∘ pX) (Sum.inl ∘ qX) circY pY qY Sum.inr
      fun s => Sum.elim (ψ s) id :=
    ⟨fun _ _ => rfl, fun s z => z.rec (fun x => (hψ s x).symm) fun _ => rfl, hiff, hp, hq⟩
  have hPZ : IsPointCube circZ (Sum.inl ∘ pX) (Sum.inl ∘ qX) := by
    intro s c hc
    rcases hP s c hc with r | r
    · exact Or.inl ⟨r.1, r.2.1, fun u v => r.2.2 (f u) (f v)⟩
    · exact Or.inr ⟨r.1, r.2.1, fun u v => r.2.2 (f u) (f v)⟩
  have hsZ : ∀ s, Surjective (circZ s) := fun s => (hs s).comp hf
  have hεZ := hX.isOddSign hPZ hP hε
  obtain ⟨e⟩ := nonempty_homologyEquiv_of_collapse hX hPZ hsZ hεZ hP hs hε d j
  obtain ⟨e'⟩ := nonempty_homologyEquiv_of_collapse hY hPZ hsZ hεZ hP' hs' hε' d j
  exact ⟨e.trans e'.symm⟩

end Cover

end KhovanovOdd
