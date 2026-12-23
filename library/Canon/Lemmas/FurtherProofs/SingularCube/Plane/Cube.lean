/-
The cube of the resolutions of a diagram, over pictures of the resolutions in the plane.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.PlanarCounts
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SaddleMaps

/-!
# The cube of the resolutions from the plane

Let curves in the plane show the resolutions of a diagram.  The groups of the links over them are
free on the labellings of the circles, and the maps of the saddles at the crossings are Khovanov's
maps, up to signs.

## Main definition

* `FurtherProofs.SingularCube.IsPlaneResolution`: such curves.

## Main result

* `FurtherProofs.SingularCube.PlaneGroups.exists_equiv`
-/

open Set Filter Function Diagram SingularInstanton

noncomputable section

namespace FurtherProofs.SingularCube

section Counts

variable {X C C' A A' : Type*} [AddCommGroup A] [AddCommGroup A'] {x : X → A →+ A}
  {x' : X → A' →+ A'}

/-- A map that commutes with each point commutes with the points of a list. -/
private theorem map_pointsMap {m : A →+ A'} (h : ∀ e a, m (x e a) = x' e (m a)) (l : List X)
    (a : A) : m (pointsMap x l a) = pointsMap x' l (m a) := by
  induction l with
  | nil => rfl
  | cons e l ih => exact (h e _).trans (congrArg (x' e) ih)

/-- The numbers of surfaces with one saddle are those of surfaces without saddles, up to sign, if
`c'` are the circles `c` with those at the saddle made one. -/
private theorem IsPlanarCount.isSaddleCount {c : X → C} {c' : X → C'} (hc : Surjective c)
    (hc' : Surjective c') {p q : X} (hcc' : ∀ y z, c' y = c' z ↔ c y = c z ∨
      (c y = c p ∨ c y = c q) ∧ (c z = c p ∨ c z = c q)) {g : A} {δ : A →+ ℤ} {g' : A'}
    {δ' : A' →+ ℤ} (h : IsPlanarCount c' x' g' δ') {s : ℤˣ}
    (hs : ∀ l, δ (pointsMap x l g) = s * δ' (pointsMap x' l g')) :
    IsSaddleCount c x g δ (c p) (c q) where
  eq_zero l k hp hq hl := by
    obtain ⟨y, rfl⟩ := hc k
    rw [hs, h.eq_zero l (c' y) fun e he h' => ?_, mul_zero]
    exact ((hcc' e y).1 h').elim (hl e he) fun h' => h'.2.elim hp hq
  exists_eq l hl h1 h2 := by
    obtain ⟨t, ht⟩ := h.exists_eq l hl fun k => by
      obtain ⟨y, rfl⟩ := hc' k
      simp only [hcc']
      by_cases hy : c y = c p ∨ c y = c q
      · refine (existsUnique_congr fun e => and_congr_right fun _ => ?_).2 h2
        exact ⟨fun h => h.elim (fun h => by rwa [h]) And.left, fun h => .inr ⟨h, hy⟩⟩
      · simpa only [hy, and_false, or_false] using
          h1 (c y) (fun h => hy (.inl h)) fun h => hy (.inr h)
    exact ⟨s * t, by rw [hs, ht, Units.val_mul]⟩
  eq_zero_of_ne l e hl := by
    rw [hs, h.eq_zero_of_ne l e (right_ne_zero_of_mul (hs l ▸ hl)), mul_zero]

end Counts

/-- Curves in the plane for the resolutions of the diagram `P`.  The edge `e` of the diagram is
marked by `V e` and `S e`, and the curves change in `W i` at the crossing `i`. -/
structure IsPlaneResolution (o : ℂ → ℝ) (P : PD) (V S : P.mirror.Edge → Set ℂ)
    (f : (Fin P.numCrossings → Fin 2) → ℂ → ℝ) (W : Fin P.numCrossings → Set ℂ) : Prop where
  isPicture (v) : IsPicture o (f v)
  areMarked (v) : AreMarked V S (f v ⁻¹' {0})
  circleOf_eq_iff (v e e') :
    P.mirror.circleOf (mirrorState v) e = P.mirror.circleOf (mirrorState v) e' ↔
      ∃ C, IsCircleOf (f v ⁻¹' {0}) C ∧ S e ∪ S e' ⊆ C
  isClosed (i) : IsClosed (W i)
  isPreconnected (i) : IsPreconnected (W i)
  le_or_le (u : Fin P.numCrossings → Fin 2) (i) : u i = 0 →
    f (update u i 1) ≤ f u ∨ f u ≤ f (update u i 1)
  eqOn (u : Fin P.numCrossings → Fin 2) (i) : u i = 0 → EqOn (f (update u i 1)) (f u) (W i)ᶜ
  subset_or_subset (v i C) : IsCircleOf (f v ⁻¹' {0}) C → Disjoint C (W i) ∨
    S (P.mirror.edgeOf (i, 0)) ⊆ C ∨ S (P.mirror.edgeOf (i, 2)) ⊆ C

/-- **The cube of the resolutions of a diagram**, up to signs. -/
theorem PlaneGroups.exists_equiv {o : ℂ → ℝ} {P : PD} {V S : P.mirror.Edge → Set ℂ}
    (T : PlaneGroups o V S) (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0)
    {f : (Fin P.numCrossings → Fin 2) → ℂ → ℝ} {W : Fin P.numCrossings → Set ℂ}
    (h : IsPlaneResolution o P V S f W)
    (F : ∀ v u : Fin P.numCrossings → Fin 2, T.Group (f v ⁻¹' {0}) →+ T.Group (f u ⁻¹' {0}))
    (hF : ∀ (u : Fin P.numCrossings → Fin 2) i, u i = 0 → T.IsMap _ _ (F (update u i 1) u)) :
    ∃ φ : ∀ v, ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+ T.Group (f v ⁻¹' {0}),
      (∀ v e, ∃ s : ℤˣ, ∀ a, T.point e _ (φ v a) =
        s • φ v (circleMap v (P.mirror.circleOf _ e) a)) ∧
      ∀ (u : Fin P.numCrossings → Fin 2) i, u i = 0 → ∃ ε : ℤˣ, ∀ a,
        F (update u i 1) u (φ _ a) = ε • φ u (edgeMap _ u i a) := by
  obtain ⟨g, δ, hg⟩ := T.exists_isGenerator
  have hsurj (v : Fin P.numCrossings → Fin 2) := P.mirror.circleOf_surjective (mirrorState v)
  choose hx hK hc using fun v =>
    hg.isPlanarCount (h.isPicture v) (h.areMarked v) (hsurj v) (h.circleOf_eq_iff v)
  have hFx (u : Fin P.numCrossings → Fin 2) (i) (hi : u i = 0) (e) (z) :
      F (update u i 1) u (T.point e _ z) = T.point e _ (F _ u z) :=
    T.map_point (hF u i hi) ((h.areMarked _).inter_eq e) ((h.areMarked u).inter_eq e) z
  -- circles with a common marked point
  have heq (v e C D) (hC : IsCircleOf (f v ⁻¹' {0}) C) (hD : IsCircleOf (f v ⁻¹' {0}) D)
      (heC : S e ⊆ C) (heD : S e ⊆ D) : C = D := by
    obtain ⟨z, hz⟩ := (h.areMarked v).nonempty e
    exact (hC.eq_or_disjoint hD).resolve_right
      (not_disjoint_iff.2 ⟨z, heC hz, heD hz⟩)
  -- the maps of a saddle between two circles
  have hsaddle (v w : Fin P.numCrossings → Fin 2) (i) (hvw : EqOn (f v) (f w) (W i)ᶜ)
      (hle : f v ≤ f w ∨ f w ≤ f v)
      (hv : P.mirror.circleOf (mirrorState v) (P.mirror.edgeOf (i, 0)) ≠
        P.mirror.circleOf (mirrorState v) (P.mirror.edgeOf (i, 2)))
      (hw : P.mirror.circleOf (mirrorState w) (P.mirror.edgeOf (i, 0)) =
        P.mirror.circleOf (mirrorState w) (P.mirror.edgeOf (i, 2))) :
      (∀ F, T.IsMap (f v ⁻¹' {0}) (f w ⁻¹' {0}) F → ∃ s : ℤˣ, F (g _) = s • g _) ∧
        ∀ F, T.IsMap (f w ⁻¹' {0}) (f v ⁻¹' {0}) F → ∃ s : ℤˣ, ∀ z, δ _ (F z) = s * δ _ z := by
    obtain ⟨a, ha, hSa⟩ := (h.areMarked v).exists_circle (P.mirror.edgeOf (i, 0))
    obtain ⟨b, hb, hSb⟩ := (h.areMarked v).exists_circle (P.mirror.edgeOf (i, 2))
    obtain ⟨c, hc, hSc⟩ := (h.circleOf_eq_iff w _ _).1 hw
    obtain ⟨hSc, hSc'⟩ := union_subset_iff.1 hSc
    refine hg.exists_saddle ho (h.isPicture v) (h.isPicture w) (h.areMarked v) (h.areMarked w)
      (h.isClosed i) (h.isPreconnected i) hvw hle ha hb hc (fun C hC => ?_) (fun C hC => ?_)
      (subset_inter hSa hSc) (subset_inter hSb hSc') ?_
    · exact (h.subset_or_subset v i C hC).imp_right
        (.imp (fun h' => heq v _ _ _ hC ha h' hSa) fun h' => heq v _ _ _ hC hb h' hSb)
    · exact (h.subset_or_subset w i C hC).imp_right
        fun h' => h'.elim (fun h' => heq w _ _ _ hC hc h' hSc) fun h' => heq w _ _ _ hC hc h' hSc'
    · rintro rfl
      exact hv ((h.circleOf_eq_iff v _ _).2 ⟨a, ha, union_subset hSa hSb⟩)
  obtain ⟨φ, h1, -, h2⟩ := exists_forall_eq_smul_edgeMap_of_isPlanarCount F
    (fun v e => T.point e _) (fun v => g _) (fun v => δ _) hx
    (fun v e => T.point_point (h.isPicture v) (h.areMarked v).univ (mem_univ e)) hK hc
    hFx fun u i hi => by
      rcases mergeOrSplit_mirrorState (P := P) hi rfl with h' | h'
      · obtain ⟨s, hs⟩ := (hsaddle _ u i (h.eqOn u i hi) (h.le_or_le u i hi) h'.1 h'.2.1).1 _
          (hF u i hi)
        refine (hc u).isSaddleCount (hsurj u) (hsurj u) (fun y z => ?_) (s := s) fun l => ?_
        · rw [← h'.2.1, or_self_iff, or_self_iff]
          exact ⟨.inl, fun h => h.elim id fun h => h.1.trans h.2.symm⟩
        · have h3 := map_pointsMap (m := zsmulAddGroupHom (s : ℤ))
            (fun e a => (map_zsmul (T.point e (f u ⁻¹' {0})) _ a).symm) l (g _)
          rw [hs]
          exact (congrArg _ h3.symm).trans (map_zsmul ..)
      · obtain ⟨s, hs⟩ := (hsaddle u _ i (h.eqOn u i hi).symm (h.le_or_le u i hi).symm h'.1
          h'.2.1).2 _ (hF u i hi)
        exact (hc _).isSaddleCount (hsurj u) (hsurj _) h'.2.2 (s := s) fun l => by
          rw [← hs, map_pointsMap (hFx u i hi)]
  exact ⟨φ, h1, h2⟩

end FurtherProofs.SingularCube
