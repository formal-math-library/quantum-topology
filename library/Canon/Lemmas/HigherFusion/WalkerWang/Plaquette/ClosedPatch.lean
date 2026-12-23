/-
The patch of a plaquette closed up by any configuration of its copy.
-/
import Canon.Lemmas.FusionTheory.VertexRule
import Canon.Lemmas.HigherFusion.WalkerWang.Plaquette.Projection

/-!
# The patch of a plaquette, closed up

The patch of a plaquette is its boundary cycle with the legs, closed up by a copy of the cycle which
the loop of the plaquette never meets. So the operator of the loop does not depend on the
configuration of the copy, and this may be chosen so that the whole patch is admissible.

## Main definitions

* `HigherFusion.WalkerWang.Patch.withCopy`: a configuration of the patch, closed up by another one.

## Main results

* `HigherFusion.WalkerWang.Patch.exists_isAdmissibleAt_withCopy`: an admissible configuration of the
  copy.
* `HigherFusion.WalkerWang.plaquetteTerm_apply_single`: the entries of a plaquette term do not
  depend on the copy.
* `HigherFusion.WalkerWang.exists_withCopy_patchConfig_eq`: neither do its configurations.
-/

open CombinatorialMapB LatticeConjectures LatticeConjectures.Doubling FusionTheory Quantum.Lattice

set_option synthInstance.maxSize 2000

namespace FusionTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} [Fintype D] [DecidableEq D]
  {V E F : Type*} {Γ : CombinatorialMapB D V E F} {dir : E → D}
  {c c' : (x : E ⊕ V) → T.SiteBasis Γ x} {r : D}

omit [DecidableEq D] in
/-- The label of a dart only depends on its edge. -/
theorem dartLabel_eq_of_inl_eq {e : E} (he : Γ.edge r = e) (h : c (Sum.inl e) = c' (Sum.inl e)) :
    T.dartLabel Γ c r = T.dartLabel Γ c' r := by
  subst he
  exact congrArg (fun x => x.1 ⟨r, rfl⟩) h

omit [DecidableEq D] in
/-- The label of an edge is determined by that of its tail. -/
theorem inl_eq_of_dartLabel_eq (hb : Γ.IsBranching dir) {e : E}
    (h : T.dartLabel Γ c (dir e) = T.dartLabel Γ c' (dir e)) : c (Sum.inl e) = c' (Sum.inl e) := by
  refine Subtype.ext (funext ?_)
  rintro ⟨r, rfl⟩
  change T.dartLabel Γ c r = T.dartLabel Γ c' r
  by_cases hr : dir (Γ.edge r) = r
  · rwa [hr] at h
  · rw [hb.dir_edge_eq_flip hr, dartLabel_flip, dartLabel_flip] at h
    simpa only [T.dual_dual] using congrArg T.dual h

/-- The states at a dart only depend on the labels at its vertex and the state of this vertex. -/
theorem isStateAt_iff_of_dartLabel_eq
    (hl : ∀ d, Γ.vert d = Γ.vert r → T.dartLabel Γ c d = T.dartLabel Γ c' d)
    (hv : c (Sum.inr (Γ.vert r)) = c' (Sum.inr (Γ.vert r))) (x : Σ a b c, T.V a b c) :
    T.IsStateAt Γ dir c r x ↔ T.IsStateAt Γ dir c' r x := by
  have h1 := vert_rot_apply Γ r
  simp only [IsStateAt, stateLabels, hl r rfl, hl _ h1,
    hl _ ((vert_rot_apply Γ (Γ.rot r)).trans h1), hv]

/-- Admissibility at a vertex only depends on the labels at the vertex and its state. -/
theorem isAdmissibleAt_iff_of_dartLabel_eq {v : V}
    (hl : ∀ d, Γ.vert d = v → T.dartLabel Γ c d = T.dartLabel Γ c' d)
    (hv : c (Sum.inr v) = c' (Sum.inr v)) :
    T.IsAdmissibleAt Γ dir c v ↔ T.IsAdmissibleAt Γ dir c' v :=
  forall₃_congr fun r hr _ => exists_congr fun x => by
    subst hr
    exact isStateAt_iff_of_dartLabel_eq hl hv x

/-- A state with the labels at a dart that is written at its vertex is the state there. -/
theorem isStateAt_of_eq_stateSite {v : V} (hv : Γ.vert r = v) {x : Σ a b c, T.V a b c}
    (hx : (x.1, x.2.1, x.2.2.1) = T.stateLabels Γ dir c r) (h : c (Sum.inr v) = stateSite x) :
    T.IsStateAt Γ dir c r x := by
  subst hv
  exact ⟨hx, (siteValue_iff _ _).2 h⟩

/-- The number of splittings of the labels that a configuration shows at a dart does not depend on
the orientation. -/
theorem card_V_stateLabels (c : (x : E ⊕ V) → T.SiteBasis Γ x) (r : D) :
    Fintype.card (T.V (T.stateLabels Γ dir c r).1 (T.stateLabels Γ dir c r).2.1
        (T.stateLabels Γ dir c r).2.2) =
      Fintype.card (T.V (T.dartLabel Γ c (Γ.rot (Γ.rot r))) (T.dartLabel Γ c (Γ.rot r))
        (T.dual (T.dartLabel Γ c r))) := by
  unfold stateLabels
  split_ifs
  · exact card_V_dual_dual T _ _ _
  · rfl

omit [DecidableEq D] in
/-- The number of ways in which the labels at a vertex fuse to the vacuum may be read off at each of
its darts. -/
theorem card_V_dartLabels (hΓ : Γ.IsTrivalent) (c : (x : E ⊕ V) → T.SiteBasis Γ x) {r r' : D}
    (hv : Γ.vert r' = Γ.vert r) :
    Fintype.card (T.V (T.dartLabel Γ c (Γ.rot (Γ.rot r'))) (T.dartLabel Γ c (Γ.rot r'))
        (T.dual (T.dartLabel Γ c r'))) =
      Fintype.card (T.V (T.dartLabel Γ c (Γ.rot (Γ.rot r))) (T.dartLabel Γ c (Γ.rot r))
        (T.dual (T.dartLabel Γ c r))) := by
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hv with rfl | rfl | rfl
  · rfl
  · simp only [hΓ.rot_rot_rot]
    rw [card_V_cyclic]
  · simp only [hΓ.rot_rot_rot]
    rw [card_V_cyclic, card_V_cyclic]

/-- The labels at an admissible vertex fuse to the vacuum. -/
theorem card_ne_zero_of_isAdmissibleAt (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir)
    (h : T.IsAdmissibleAt Γ dir c (Γ.vert r)) :
    Fintype.card (T.V (T.dartLabel Γ c (Γ.rot (Γ.rot r))) (T.dartLabel Γ c (Γ.rot r))
      (T.dual (T.dartLabel Γ c r))) ≠ 0 := by
  obtain ⟨r₀, ⟨hv, hr₀⟩, -⟩ := hb.existsUnique_isRoot hΓ (Γ.vert r)
  obtain ⟨⟨a₁, a₂, a₃, ψ⟩, hx, -⟩ := h r₀ hv (Or.inl hr₀)
  rw [← card_V_dartLabels hΓ c hv, ← card_V_stateLabels (dir := dir), ← hx]
  exact (Fintype.card_pos_iff.2 ⟨ψ⟩).ne'

/-- Where the labels at a vertex fuse to the vacuum a state of the vertex makes it admissible. -/
theorem exists_site_isAdmissibleAt (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir)
    (h : Fintype.card (T.V (T.dartLabel Γ c (Γ.rot (Γ.rot r))) (T.dartLabel Γ c (Γ.rot r))
      (T.dual (T.dartLabel Γ c r))) ≠ 0) :
    ∃ o : T.SiteBasis Γ (Sum.inr (Γ.vert r)), ∀ c' : (x : E ⊕ V) → T.SiteBasis Γ x,
      (∀ d, Γ.vert d = Γ.vert r → T.dartLabel Γ c' d = T.dartLabel Γ c d) →
        c' (Sum.inr (Γ.vert r)) = o → T.IsAdmissibleAt Γ dir c' (Γ.vert r) := by
  obtain ⟨r₀, ⟨hv, hr₀⟩, hu⟩ := hb.existsUnique_isRoot hΓ (Γ.vert r)
  rw [← card_V_dartLabels hΓ c hv, ← card_V_stateLabels (dir := dir)] at h
  obtain ⟨ψ⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero h)
  refine ⟨stateSite ⟨_, _, _, ψ⟩, fun c' hl ho r' hr' hroot => ?_⟩
  obtain rfl := hu r' ⟨hr', hroot.resolve_right fun h' => h' r₀ hv hr₀⟩
  refine ⟨⟨_, _, _, ψ⟩, isStateAt_of_eq_stateSite hr' ?_ ho⟩
  have h1 := vert_rot_apply Γ r'
  simp only [stateLabels, hl r' hr', hl _ (h1.trans hr'),
    hl _ (((vert_rot_apply Γ (Γ.rot r')).trans h1).trans hr')]

end FusionTheory

namespace LatticeConjectures.PlaquetteCurves

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P) {T : FusionTheory M} (B : T.Braiding)
  (b : {dir : E → D // Γ.IsBranching dir}) {p : P}

/-- **The operator of a curve only sees the states along the curve**, once the configurations agree
away from it. -/
theorem entries_loopOp_congr {c₁ c₁' c₂ c₂' : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hl : ∀ d, Γ.vert d ∈ L.plaquetteVertices p → T.dartLabel Γ c₁ d = T.dartLabel Γ c₂ d ∧
      T.dartLabel Γ c₁' d = T.dartLabel Γ c₂' d)
    (hv : ∀ v ∈ L.plaquetteVertices p, c₁ (Sum.inr v) = c₂ (Sum.inr v) ∧
      c₁' (Sum.inr v) = c₂' (Sum.inr v))
    (he : ∀ e, (∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e) →
      (T.dartLabel Γ c₁' (b.1 e) = T.dartLabel Γ c₁ (b.1 e) ↔
        T.dartLabel Γ c₂' (b.1 e) = T.dartLabel Γ c₂ (b.1 e)))
    (hv' : ∀ v, v ∉ L.plaquetteVertices p →
      (c₁' (Sum.inr v) = c₁ (Sum.inr v) ↔ c₂' (Sum.inr v) = c₂ (Sum.inr v))) (s : M) :
    entries (L.loopOp T B b p s) c₁' c₁ = entries (L.loopOp T B b p s) c₂' c₂ := by
  have hs : Γ.vert (L.start p).1 ∈ L.plaquetteVertices p :=
    List.mem_toFinset.2 (List.mem_map.2 ⟨_, L.mem_loop_iff_iterate.2 ⟨0, rfl⟩, rfl⟩)
  have hd : T.dartLabel Γ c₁ (b.1 (Γ.edge (L.start p).1)) =
      T.dartLabel Γ c₂ (b.1 (Γ.edge (L.start p).1)) ∧
      T.dartLabel Γ c₁' (b.1 (Γ.edge (L.start p).1)) =
        T.dartLabel Γ c₂' (b.1 (Γ.edge (L.start p).1)) := by
    by_cases h : b.1 (Γ.edge (L.start p).1) = (L.start p).1
    · rw [h]
      exact hl _ hs
    · rw [b.2.dir_edge_eq_flip h]
      simp only [dartLabel_flip]
      exact (hl _ hs).imp (congrArg _) (congrArg _)
  simp only [entries, PlaquetteCurves.loopOp, StarAlgEquiv.symm_apply_apply, Matrix.of_apply]
  refine if_congr (and_congr (forall₂_congr he) (forall₂_congr hv')) ?_ rfl
  rw [hd.1, hd.2]
  refine Finset.sum_congr rfl fun X' _ => Finset.sum_congr rfl fun X _ => if_congr ?_ rfl rfl
  refine forall₄_congr fun w r hr _ => ?_
  have h1 : Γ.vert r ∈ L.plaquetteVertices p := hr ▸ w.2
  exact and_congr
    (isStateAt_iff_of_dartLabel_eq (fun d hd => (hl d (hd ▸ h1)).2) (hv _ h1).2 _)
    (isStateAt_iff_of_dartLabel_eq (fun d hd => (hl d (hd ▸ h1)).1) (hv _ h1).1 _)

end LatticeConjectures.PlaquetteCurves

namespace HigherFusion.WalkerWang.Patch

variable {k : ℕ} {ori : Fin k → Bool} {M : Type} [Fintype M] [DecidableEq M]
  {T : FusionTheory M}

/-- The configuration of a prism that is `d` on the copy of its cycle and `e` on the cycle and the
rungs. -/
def withCopy (d e : (y : Edge k ⊕ (Bool × Fin k)) → T.SiteBasis (prism ori) y) :
    (y : Edge k ⊕ (Bool × Fin k)) → T.SiteBasis (prism ori) y
  | Sum.inl (Sum.inl (true, i)) => d (Sum.inl (Sum.inl (true, i)))
  | Sum.inr (true, i) => d (Sum.inr (true, i))
  | y => e y

variable {d d' e : (y : Edge k ⊕ (Bool × Fin k)) → T.SiteBasis (prism ori) y}

/-- On the edges of the copy the first configuration is seen. -/
theorem withCopy_inl_true (i : Fin k) :
    withCopy d e (Sum.inl (Sum.inl (true, i))) = d (Sum.inl (Sum.inl (true, i))) :=
  rfl

/-- At the vertices of the copy the first configuration is seen. -/
theorem withCopy_inr_true (i : Fin k) :
    withCopy d e (Sum.inr (true, i)) = d (Sum.inr (true, i)) :=
  rfl

/-- At the vertices of the cycle the second configuration is seen. -/
theorem withCopy_inr_false (i : Fin k) :
    withCopy d e (Sum.inr (false, i)) = e (Sum.inr (false, i)) :=
  rfl

/-- On the edges off the copy the second configuration is seen. -/
theorem withCopy_inl {x : Edge k} (hx : ∀ i, x ≠ Sum.inl (true, i)) :
    withCopy d e (Sum.inl x) = e (Sum.inl x) := by
  rcases x with ⟨_ | _, i⟩ | i
  · rfl
  · exact absurd rfl (hx i)
  · rfl

/-- A configuration is closed up by itself. -/
theorem withCopy_self (d : (y : Edge k ⊕ (Bool × Fin k)) → T.SiteBasis (prism ori) y) :
    withCopy d d = d := by
  funext y
  rcases y with (⟨_ | _, i⟩ | i) | ⟨_ | _, i⟩ <;> rfl

/-- The copy may be exchanged. -/
theorem withCopy_withCopy : withCopy d (withCopy d' e) = withCopy d e := by
  funext y
  rcases y with (⟨_ | _, i⟩ | i) | ⟨_ | _, i⟩ <;> rfl

/-- The labels at a vertex of the cycle do not depend on the copy. -/
theorem dartLabel_withCopy (i : Fin k) (j : Fin 3) :
    T.dartLabel (prism ori) (withCopy d e) (false, i, j) =
      T.dartLabel (prism ori) e (false, i, j) :=
  dartLabel_eq_of_inl_eq rfl <| withCopy_inl fun k => by fin_cases j <;> simp [prism, edgeOf]

/-- Admissibility at a vertex of the cycle does not depend on the copy. -/
theorem isAdmissibleAt_withCopy {dir : Edge k → Dart k} (i : Fin k) :
    T.IsAdmissibleAt (prism ori) dir (withCopy d e) (false, i) ↔
      T.IsAdmissibleAt (prism ori) dir e (false, i) := by
  refine isAdmissibleAt_iff_of_dartLabel_eq (c := withCopy d e) (c' := e) ?_ rfl
  rintro ⟨s, l, j⟩ hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hv
  exact dartLabel_withCopy _ _

/-- **Closing up a prism**: a configuration that is admissible at the vertices of the cycle becomes
admissible with the mirror image of its labels on the copy. -/
theorem exists_isAdmissibleAt_withCopy (hori : (prism ori).IsTrivalent)
    (b : {dir : Edge k → Dart k // (prism ori).IsBranching dir})
    (he : ∀ i, T.IsAdmissibleAt (prism ori) b.1 e (false, i)) :
    ∃ d, ∀ v, T.IsAdmissibleAt (prism ori) b.1 (withCopy d e) v := by
  have hflip : ∀ x : Dart k, (!((prism ori).flip x).1, ((prism ori).flip x).2) =
      (prism ori).flip (!x.1, x.2) := by
    rintro ⟨s, i, j⟩
    fin_cases j <;> rfl
  have hrot : ∀ s i j, (prism ori).rot (s, i, j) =
      (s, i, succSlot (bif s then !ori i else ori i) j) := fun _ _ _ => rfl
  have hslot : ∀ o : Bool, succSlot (!o) (succSlot (!o) 0) = succSlot o 0 ∧
    succSlot o (succSlot o 0) = succSlot (!o) 0 := by decide
  -- the labels on the copy are those on the cycle, mirrored
  let ℓ : (x : Edge k) → T.SiteBasis (prism ori) (Sum.inl x) := fun x =>
    ⟨fun y => T.dual (T.dartLabel (prism ori) e (!y.1.1, y.1.2)), fun y => by
      beta_reduce
      rw [hflip, dartLabel_flip]⟩
  have hcopy : ∀ m : (y : Edge k ⊕ (Bool × Fin k)) → T.SiteBasis (prism ori) y,
      (∀ x, m (Sum.inl x) = ℓ x) → ∀ i j, T.dartLabel (prism ori) (withCopy m e) (true, i, j) =
        T.dual (T.dartLabel (prism ori) e (false, i, j)) := by
    intro m hm i j
    have hedge : ∀ l, (prism ori).edge (true, i, j) = Sum.inl (true, l) →
        T.dartLabel (prism ori) (withCopy m e) (true, i, j) =
          T.dual (T.dartLabel (prism ori) e (false, i, j)) := fun l hl =>
      (dartLabel_eq_of_inl_eq (c := withCopy m e) (c' := m) hl rfl).trans
        (congrArg (fun x => x.1 ⟨(true, i, j), rfl⟩) (hm _))
    fin_cases j
    · exact hedge _ rfl
    · exact hedge _ rfl
    · have h : (prism ori).edge (true, i, 2) = Sum.inr i := rfl
      exact (dartLabel_eq_of_inl_eq h (withCopy_inl fun _ => Sum.inr_ne_inl)).trans
        (dartLabel_flip _ (false, i, 2))
  let m : (y : Edge k ⊕ (Bool × Fin k)) → T.SiteBasis (prism ori) y
    | Sum.inl x => ℓ x
    | Sum.inr v => e (Sum.inr v)
  have hsite : ∀ i, ∃ o : T.SiteBasis (prism ori) (Sum.inr (true, i)),
      ∀ m' : (y : Edge k ⊕ (Bool × Fin k)) → T.SiteBasis (prism ori) y,
      (∀ x, (prism ori).vert x = (true, i) →
        T.dartLabel (prism ori) m' x = T.dartLabel (prism ori) (withCopy m e) x) →
      m' (Sum.inr (true, i)) = o → T.IsAdmissibleAt (prism ori) b.1 m' (true, i) := by
    intro i
    refine exists_site_isAdmissibleAt (r := (true, i, 0)) hori b.2 ?_
    have h := card_ne_zero_of_isAdmissibleAt (r := (false, i, 0)) hori b.2 (he i)
    simp only [hrot, cond_true, cond_false] at h ⊢
    rw [hcopy m fun _ => rfl, hcopy m fun _ => rfl, hcopy m fun _ => rfl, (hslot _).1,
      card_V_dual_dual, T.dual_dual, ← (hslot _).2]
    exact h
  choose o ho using hsite
  refine ⟨fun y => match y with
    | Sum.inl x => ℓ x
    | Sum.inr (true, i) => o i
    | Sum.inr (false, i) => e (Sum.inr (false, i)), ?_⟩
  rintro ⟨_ | _, i⟩
  · exact (isAdmissibleAt_withCopy i).2 (he i)
  · refine ho i _ ?_ rfl
    rintro x -
    refine dartLabel_eq_of_inl_eq rfl ?_
    rcases (prism ori).edge x with ⟨_ | _, l⟩ | l <;> rfl

end HigherFusion.WalkerWang.Patch

namespace HigherFusion.WalkerWang

open Patch (withCopy)

variable {M : Type} [Fintype M] [DecidableEq M] {S : HalfSpaceLattice} {T : FusionTheory M}
  {B : T.Braiding} {P : Plaquette}
  {d d' e e' : (y : Patch.Edge (loopLength S P) ⊕ (Bool × Fin (loopLength S P))) →
    T.SiteBasis (Patch.prism (visitOri S P)) y}
  {c : ∀ x : plaquetteSites S P, Fin (localDim T x)}

/-- The string operators of a plaquette do not see the copy. -/
theorem entries_loopOp_withCopy (s : M) :
    entries ((plaquetteLoop S P).loopOp T B (patchBranching S P) () s)
        (withCopy d e') (withCopy d e) =
      entries ((plaquetteLoop S P).loopOp T B (patchBranching S P) () s)
        (withCopy d' e') (withCopy d' e) := by
  refine (plaquetteLoop S P).entries_loopOp_congr B (patchBranching S P) ?_ ?_ ?_ ?_ s
  · rintro ⟨x, i, j⟩ hx
    obtain rfl : x = false := (plaquetteVertices_plaquetteLoop P _).1 hx
    simp only [Patch.dartLabel_withCopy, and_self]
  · rintro ⟨x, i⟩ hx
    obtain rfl : x = false := (plaquetteVertices_plaquetteLoop P _).1 hx
    exact ⟨rfl, rfl⟩
  · rintro x -
    have hb := (patchBranching S P).2.1 x
    by_cases hx : ∃ i, x = Sum.inl (true, i)
    · obtain ⟨i, rfl⟩ := hx
      exact iff_of_true (dartLabel_eq_of_inl_eq hb rfl) (dartLabel_eq_of_inl_eq hb rfl)
    · have h := fun m m' => dartLabel_eq_of_inl_eq hb
        (Patch.withCopy_inl (T := T) (ori := visitOri S P) (d := m) (e := m') (not_exists.1 hx))
      rw [h, h, h, h]
  · rintro ⟨x, i⟩ hx
    cases x
    · exact absurd ((plaquetteVertices_plaquetteLoop P _).2 rfl) hx
    · exact iff_of_true rfl rfl

/-- **The operator of a plaquette does not see the copy** that closes up its patch. -/
theorem entries_plaquetteOp_withCopy :
    entries ((plaquetteLoop S P).plaquetteOp T B (patchBranching S P) ())
        (withCopy d e') (withCopy d e) =
      entries ((plaquetteLoop S P).plaquetteOp T B (patchBranching S P) ())
        (withCopy d' e') (withCopy d' e) := by
  simp only [entries, PlaquetteCurves.plaquetteOp, map_smul, map_sum, Matrix.smul_apply,
    Matrix.sum_apply]
  exact congrArg _ (Finset.sum_congr rfl fun s _ => congrArg _ (entries_loopOp_withCopy s))

/-- The copy in the patch of a plaquette is the same for all configurations. -/
theorem withCopy_patchConfig (c c' : ∀ x : plaquetteSites S P, Fin (localDim T x)) :
    withCopy (patchConfig S T P c) (patchConfig S T P c') = patchConfig S T P c' := by
  funext y
  rcases y with x | ⟨_ | _, i⟩
  · by_cases hx : ∃ i, x = Sum.inl (true, i)
    · obtain ⟨i, rfl⟩ := hx
      rw [Patch.withCopy_inl_true]
      rfl
    · exact Patch.withCopy_inl (not_exists.1 hx)
  · rw [Patch.withCopy_inr_false]
  · rw [Patch.withCopy_inr_true]
    rfl

open scoped Classical in
/-- **An entry of a plaquette term on a closed patch**: between configurations that are admissible
at the nodes it may be read with any configuration of the copy. -/
theorem plaquetteTerm_apply_single (c' c : ∀ x : plaquetteSites S P, Fin (localDim T x)) :
    plaquetteTerm S T B P (EuclideanSpace.single c 1) c' =
      if (∀ i, IsAdmissibleAt S T c' (visit S P i).node) ∧
          ∀ i, IsAdmissibleAt S T c (visit S P i).node then
        entries ((plaquetteLoop S P).plaquetteOp T (mirrorBraiding B) (patchBranching S P) ())
          (withCopy d (patchConfig S T P c')) (withCopy d (patchConfig S T P c))
      else 0 := by
  have h : plaquetteTerm S T B P (EuclideanSpace.single c 1) c' =
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (plaquetteTerm S T B P) c' c := by
    conv_lhs => rw [← (Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply (plaquetteTerm S T B P)]
    rw [EuclideanSpace.single, ← PiLp.toLp_single, Matrix.toEuclideanCLM_toLp,
      Matrix.mulVec_single_one]
    rfl
  rw [h, plaquetteTerm_entries, entries_plaquetteOp_withCopy (d' := patchConfig S T P c),
    withCopy_patchConfig, withCopy_patchConfig]

/-- **The operator of a plaquette stays among the configurations of the plaquette**, with any
configuration of the copy. -/
theorem exists_withCopy_patchConfig_eq
    (h : entries ((plaquetteLoop S P).plaquetteOp T (mirrorBraiding B) (patchBranching S P) ()) e
      (withCopy d (patchConfig S T P c)) ≠ 0) :
    ∃ c' : ∀ x : plaquetteSites S P, Fin (localDim T x),
      (∀ i, IsAdmissibleAt S T c' (visit S P i).node) ∧ withCopy d (patchConfig S T P c') = e := by
  obtain ⟨hedge, hvert, -⟩ := conditions_of_plaquetteOp_ne_zero (plaquetteLoop S P) _ _ h
  have he : withCopy d e = e := by
    funext y
    rcases y with x | ⟨_ | _, i⟩
    · by_cases hx : ∃ i, x = Sum.inl (true, i)
      · obtain ⟨i, rfl⟩ := hx
        rw [Patch.withCopy_inl_true]
        exact ((inl_eq_of_dartLabel_eq (patchBranching S P).2 (hedge (Sum.inl (true, i))
          (edge_ne_of_mem_plaquetteLoop P _ (by simp)))).trans (Patch.withCopy_inl_true i)).symm
      · exact Patch.withCopy_inl (not_exists.1 hx)
    · rw [Patch.withCopy_inr_false]
    · rw [Patch.withCopy_inr_true]
      exact (hvert (true, i) fun hmem =>
        Bool.noConfusion ((plaquetteVertices_plaquetteLoop P _).1 hmem)).symm
  rw [← he, entries_plaquetteOp_withCopy (d' := patchConfig S T P c), Patch.withCopy_self] at h
  obtain ⟨c', hc', h'⟩ := exists_patchConfig_eq_of_entries_ne_zero P h
  exact ⟨c', hc', by rw [h', Patch.withCopy_withCopy, he]⟩

end HigherFusion.WalkerWang
