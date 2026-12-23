/-
The families at the two vertices of a tetrahedron, for the edges at its first vertex.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualFamilies
import Canon.Lemmas.LatticeConjectures.CraneYetter.IdleFace
import Canon.Lemmas.LatticeConjectures.CraneYetter.LoopShapes
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageModel
import Canon.Lemmas.LatticeConjectures.CraneYetter.TetrahedronValue

/-!
# The nets at a tetrahedron whose first vertex is lifted

Only the curves of the three edges at the first vertex are selected. Their points all lie below.
The inner edge carries the edge to the second and to the last vertex. At the lower vertex of a
positive tetrahedron, and at the upper one of a negative one, an arc joins the legs at the edge
to the third; at the other vertex the two strands stay on the first leg. So the factor of the
tetrahedron is the local model of the first place.

## Main results

* `LatticeConjectures.DualCellulation.Gluing.innerFamily_first_arc`,
  `innerFamily_first_keep`: the two vertices on the labels of the loops.
* `LatticeConjectures.tetEntry_firstPlace`: the factor of the tetrahedron.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB LatticeConjectures.Modular
open LatticeConjectures.Skein.Splittings (theoryCoupon theoryCouponDual)

universe u v w

namespace LatticeConjectures

section Model

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)
  {x m z a₃ a₁ a₂ a₀ c₃ c₁ c₂ c₀ : M}

/-- The trace of the two shapes of the first place, the empty face a unitor, is the model. -/
theorem qtrace_firstShapes (h₀ : c₀ = a₀)
    (u : simpleObj T a₃ ⊗ simpleObj T a₁ ⟶ simpleObj T a₂ ⊗ simpleObj T a₀)
    (f₃ : simpleObj T c₃ ⟶ (simpleObj T (T.dual x) ⊗ simpleObj T m) ⊗ simpleObj T a₃)
    (f₁ : simpleObj T c₁ ⟶ (simpleObj T (T.dual m) ⊗ simpleObj T z) ⊗ simpleObj T a₁)
    (g₂ : (simpleObj T (T.dual x) ⊗ simpleObj T z) ⊗ simpleObj T a₂ ⟶ simpleObj T c₂)
    {n₀ : 𝟙_ T.Obj ⊗ simpleObj T a₀ ⟶ simpleObj T c₀}
    (hn : n₀ = (λ_ (simpleObj T a₀)).hom ≫ eqToHom (congrArg (simpleObj T) h₀.symm))
    (i : splitIndex T c₃ c₁ c₂ c₀) :
    letI := B.braidedCategory
    letI := labelPairing (T := T) m
    qtrace ((f₃ ⊗ₘ f₁) ≫ adjointHom (LocalModel.threeArc (simpleObj T (T.dual x)) (simpleObj T z)
        (simpleObj T a₃) (simpleObj T a₁) (Y := simpleObj T m) (Y' := simpleObj T (T.dual m))) ≫
      (simpleObj T (T.dual x) ⊗ simpleObj T z) ◁ u ≫ LocalModel.keepLeft _ _ _ ≫
        (g₂ ⊗ₘ n₀) ≫ theoryCouponDual i) =
      modelTrace₀ B x m z u f₃ f₁ g₂
        (theoryCouponDual (castIndex (ι := splitIndex T) rfl rfl rfl h₀ i)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  let _ := labelPairing (T := T) m
  let _ := labelPairingReverse (T := T) m
  subst h₀ hn
  rw [adjointHom_threeArc B (Y := simpleObj T m) (Y' := simpleObj T (T.dual m)) rfl,
    eqToHom_refl, Category.comp_id]
  rfl

end Model

end LatticeConjectures

namespace LatticeConjectures.DualCellulation

/-- A point on the middle of a side below. -/
abbrev lowPoint (k i : Fin 3) : LocalPoint :=
  ⟨k, false, false, i⟩

/-- The selected points of a vertex. -/
theorem filter_avoidsPlace_zero : ∀ pos s top,
    (localSide 0 false top s).filter (avoidsPlace 0 pos s) =
        below (bif s then [lowPoint 0 0, lowPoint 0 1] else [lowPoint 0 2, lowPoint 0 1]) top ∧
      (localSide (firstDart s) false top (!s)).filter (avoidsPlace 0 pos s) =
        below (bif s then [lowPoint 2 2, lowPoint 2 1] else [lowPoint 1 0, lowPoint 1 1]) top ∧
      (localSide (secondDart s) false top (!s)).filter (avoidsPlace 0 pos s) =
        below (bif pos == s then [] else
          bif s then [lowPoint 1 2, lowPoint 1 1] else [lowPoint 2 0, lowPoint 2 1]) top ∧
      (localSide 1 true (!s) (!s)).filter (avoidsPlace 0 pos s) = [] := by
  decide

namespace Gluing

noncomputable section

variable {Tet : Type u} {Tri : Type v} {Q : Type w} (G : Gluing Tet Tri Q)

/-- A point in the middle of the inner edge below, seen from the other vertex. -/
theorem joinPoint_localPoint_inner [Finite Tet] (σ : Tet) (s : Bool) (i : Fin 3) :
    joinPoint (G.localPoint σ s (lowPoint 0 i)) = G.localPoint σ (!s) (lowPoint 0 i.rev) := by
  have hf : G.flipPerm ((σ, s), 0) = ((σ, !s), 0) := G.dartEquiv.injective (by
    rw [G.dartEquiv_flipPerm, G.dartEquiv_inner, G.dartEquiv_inner])
  refine G.pointEquiv.injective ?_
  rw [localPoint, localPoint, Equiv.apply_symm_apply, G.pointEquiv_apply]
  have key : ∀ (d : (Tet × Bool) × Fin 3) (i' : Fin (sideCount d.2 false false)),
      d = ((σ, !s), 0) → (i' : ℕ) = i.rev →
      ((d.1, ⟨d.2, false, false, i'⟩) : (Tet × Bool) × LocalPoint) =
        ((σ, !s), lowPoint 0 i.rev) := by
    rintro _ i' rfl h
    obtain rfl : i' = i.rev := Fin.ext h
    rfl
  refine key _ _ hf ?_
  have h3 : G.dualMap.sidePoints edgeCount cornerCount ((σ, s), 0) false false = 3 :=
    G.sidePoints_eq _ _ _
  simp only [joinPoint, pointEquiv, Equiv.coe_fn_symm_mk, Fin.val_rev]
  exact congrArg (fun n => n - ((i : ℕ) + 1)) h3

variable [Fintype Tet] [DecidableEq Tet]

section Words

variable {act : G.Plaquette → Bool} {σ : Tet} {s : Bool} (hact : ∀ y,
  act (pointCurve (ofSystem G.dualSystem) (G.localPoint σ s y)) = avoidsPlace 0 (G.pos σ) s y)

include hact

/-- The strings on the inner edge: the edges to the second and the last vertex. -/
theorem bundleWord_first_root :
    bundleWord (ofSystem G.dualSystem) act G.dualDir (G.dualMap.edge ((σ, s), 0)) =
      below [G.localPoint σ false (lowPoint 0 2), G.localPoint σ false (lowPoint 0 1)] := by
  funext top
  rw [G.bundleWord_root hact, (filter_avoidsPlace_zero _ _ _).1]
  cases top <;> cases s <;>
    simp only [below, cond_false, cond_true, Bool.not_true, List.map_cons, List.map_nil,
      Function.comp_apply, id_eq, G.joinPoint_localPoint_inner,
      (by decide : (0 : Fin 3).rev = 2), (by decide : (1 : Fin 3).rev = 1)] <;> rfl

/-- The strings on the first leg. -/
theorem bundleWord_first_firstLeg :
    bundleWord (ofSystem G.dualSystem) act G.dualDir
        (G.dualMap.edge (G.dualMap.firstLeg G.dualDir ((σ, s), 0))) =
      below (bif s then [G.localPoint σ s (lowPoint 2 2), G.localPoint σ s (lowPoint 2 1)]
        else [joinPoint (G.localPoint σ s (lowPoint 1 0)),
          joinPoint (G.localPoint σ s (lowPoint 1 1))]) := by
  funext top
  rw [G.bundleWord_firstLeg hact, (filter_avoidsPlace_zero _ _ _).2.1]
  cases top <;> cases s <;> rfl

/-- The strings on the second leg: none where the two strands stay on the first. -/
theorem bundleWord_first_secondLeg :
    bundleWord (ofSystem G.dualSystem) act G.dualDir
        (G.dualMap.edge (G.dualMap.secondLeg G.dualDir ((σ, s), 0))) =
      below (bif G.pos σ == s then [] else
        bif s then [G.localPoint σ s (lowPoint 1 2), G.localPoint σ s (lowPoint 1 1)]
        else [joinPoint (G.localPoint σ s (lowPoint 2 0)),
          joinPoint (G.localPoint σ s (lowPoint 2 1))]) := by
  funext top
  rw [G.bundleWord_secondLeg hact, (filter_avoidsPlace_zero _ _ _).2.2.1]
  cases top <;> cases s <;> cases G.pos σ <;> rfl

/-- No curve at the first vertex takes a corner. -/
theorem cornerWord_first :
    cornerWord (ofSystem G.dualSystem) act ((σ, s), 0) (!s) = fun _ => [] := by
  funext i
  by_cases hi : i = 1
  · subst hi
    rw [G.cornerWord_middle hact, (filter_avoidsPlace_zero _ _ false).2.2.2]
    rfl
  · exact G.cornerWord_outer hi

omit hact

end Words

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

variable {act : G.Plaquette → Bool} {σ : Tet} {lab : G.Plaquette → M}
  (hact : ∀ s y, act (pointCurve (ofSystem G.dualSystem) (G.localPoint σ s y)) =
    avoidsPlace 0 (G.pos σ) s y)
  {bx bm bz : Bool} {x m z : M}

include hact

/-- The strings on the inner edge, as an edge of the tetrahedron. -/
theorem bundleWord_first_inner :
    bundleWord (ofSystem G.dualSystem) act G.dualDir (.inl σ) =
      below [G.localPoint σ false (lowPoint 0 2), G.localPoint σ false (lowPoint 0 1)] := by
  rw [← G.edge_root σ false]
  exact G.bundleWord_first_root (hact false)

variable {s : Bool} {f₁ f₂ s₁ s₂ : G.Point}

/-- The chords from the inner edge at the vertex where both strands stay on the first leg. -/
theorem vertexChord_first_keep (hs : G.pos σ = s)
    (w₁ : bundleWord (ofSystem G.dualSystem) act G.dualDir
      (.inr (G.face σ (statePair (G.pos σ) s).1)) = below [f₁, f₂]) :
    vertexChord (ofSystem G.dualSystem) (!s)
        (joinPoint (G.localPoint σ false (lowPoint 0 2))) = f₁ ∧
      vertexChord (ofSystem G.dualSystem) (!s)
        (joinPoint (G.localPoint σ false (lowPoint 0 1))) = f₂ := by
  have v₁ := (G.edge_legs σ s).1.symm ▸ w₁
  have e₁ := congrFun (v₁.symm.trans (G.bundleWord_first_firstLeg (hact s))) false
  cases s
  all_goals
    simp only [below, cond_false, cond_true, List.cons.injEq, and_true] at e₁
    obtain ⟨rfl, rfl⟩ := e₁
  · have c : ∀ y y', localChord false y = y' → vertexChord (ofSystem G.dualSystem) true
        (joinPoint (G.localPoint σ false y)) = joinPoint (G.localPoint σ false y') := fun _ _ h =>
      G.vertexChord_endPoint σ false true (hs.symm ▸ h)
    exact ⟨c _ _ (by decide), c _ _ (by decide)⟩
  · have c : ∀ i y', localChord true (lowPoint 0 i.rev) = y' →
        vertexChord (ofSystem G.dualSystem) false
          (joinPoint (G.localPoint σ false (lowPoint 0 i))) = G.localPoint σ true y' := fun i _ h =>
      (congrArg (vertexChord (ofSystem G.dualSystem) false)
        (G.joinPoint_localPoint_inner σ false i)).trans
        (G.vertexChord_endPoint σ true false (hs.symm ▸ h))
    exact ⟨c _ _ (by decide), c _ _ (by decide)⟩

/-- The chords at the vertex with the arc. -/
theorem vertexChord_first_arc (hs : G.pos σ = !s)
    (w₁ : bundleWord (ofSystem G.dualSystem) act G.dualDir
      (.inr (G.face σ (statePair (G.pos σ) s).1)) = below [f₁, f₂])
    (w₂ : bundleWord (ofSystem G.dualSystem) act G.dualDir
      (.inr (G.face σ (statePair (G.pos σ) s).2)) = below [s₁, s₂]) :
    vertexChord (ofSystem G.dualSystem) (!s)
        (joinPoint (G.localPoint σ false (lowPoint 0 2))) = f₁ ∧
      vertexChord (ofSystem G.dualSystem) (!s)
        (joinPoint (G.localPoint σ false (lowPoint 0 1))) = s₂ ∧
      vertexChord (ofSystem G.dualSystem) (!s) f₂ = s₁ := by
  have v₁ := (G.edge_legs σ s).1.symm ▸ w₁
  have v₂ := (G.edge_legs σ s).2.symm ▸ w₂
  have e₁ := congrFun (v₁.symm.trans (G.bundleWord_first_firstLeg (hact s))) false
  have e₂ := congrFun (v₂.symm.trans (G.bundleWord_first_secondLeg (hact s))) false
  rw [hs, show ((!s) == s) = false by cases s <;> rfl] at e₂
  cases s
  all_goals
    simp only [below, cond_false, cond_true, List.cons.injEq, and_true] at e₁ e₂
    obtain ⟨rfl, rfl⟩ := e₁
    obtain ⟨rfl, rfl⟩ := e₂
  · have c : ∀ y y', localChord true y = y' → vertexChord (ofSystem G.dualSystem) true
        (joinPoint (G.localPoint σ false y)) = joinPoint (G.localPoint σ false y') := fun _ _ h =>
      G.vertexChord_endPoint σ false true (hs.symm ▸ h)
    exact ⟨c _ _ (by decide), c _ _ (by decide), c _ _ (by decide)⟩
  · have c : ∀ i y', localChord false (lowPoint 0 i.rev) = y' →
        vertexChord (ofSystem G.dualSystem) false
          (joinPoint (G.localPoint σ false (lowPoint 0 i))) = G.localPoint σ true y' := fun i _ h =>
      (congrArg (vertexChord (ofSystem G.dualSystem) false)
        (G.joinPoint_localPoint_inner σ false i)).trans
        (G.vertexChord_endPoint σ true false (hs.symm ▸ h))
    refine ⟨c _ _ (by decide), c _ _ (by decide), ?_⟩
    exact G.vertexChord_endPoint σ true false (hs.symm ▸ by decide)

omit [Fintype M] [DecidableEq M] in
/-- The strands of the inner edge carry the labels of those of the face opposite the third
vertex. -/
theorem pointLabel_first_inner {a₂ b₂ : G.Point}
    (w₂ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr (G.face σ 2)) = below [a₂, b₂]) :
    Modular.pointLabel (ofSystem G.dualSystem) lab (G.localPoint σ false (lowPoint 0 2)) =
        Modular.pointLabel (ofSystem G.dualSystem) lab a₂ ∧
      Modular.pointLabel (ofSystem G.dualSystem) lab (G.localPoint σ false (lowPoint 0 1)) =
        Modular.pointLabel (ofSystem G.dualSystem) lab b₂ := by
  obtain ⟨h₁, h₂⟩ := G.vertexChord_first_keep hact (s := G.pos σ) rfl
    (by rw [show (statePair (G.pos σ) (G.pos σ)).1 = 2 by cases G.pos σ <;> rfl]; exact w₂)
  have key : ∀ out (q : G.Point), Modular.pointLabel (ofSystem G.dualSystem) lab
      (vertexChord (ofSystem G.dualSystem) out (joinPoint q)) =
        Modular.pointLabel (ofSystem G.dualSystem) lab q := fun out q => by
    refine (pointLabel_vertexChord lab out _).trans ?_
    erw [Modular.pointLabel_joinPoint]
    exact Prod.ext rfl (Bool.not_not _)
  exact ⟨(key _ _).symm.trans (congrArg _ h₁), (key _ _).symm.trans (congrArg _ h₂)⟩

variable (hx : Modular.pointLabel (ofSystem G.dualSystem) lab
    (G.localPoint σ false (lowPoint 0 2)) = opposite (loopSeen T bx x))
  (hz : Modular.pointLabel (ofSystem G.dualSystem) lab (G.localPoint σ false (lowPoint 0 1)) =
    loopSeen T bz z)

/-- **The vertex with the arc**: the edge to the third vertex joins the legs. -/
theorem innerFamily_first_arc (hs : G.pos σ = !s) {t t' : Tri}
    (q : G.face σ (statePair (G.pos σ) s).1 = t) (q' : G.face σ (statePair (G.pos σ) s).2 = t')
    (w₁ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr t) = below [f₁, f₂])
    (w₂ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr t') = below [s₁, s₂])
    (hf : Modular.pointLabel (ofSystem G.dualSystem) lab f₁ = opposite (loopSeen T bx x))
    (hm : Modular.pointLabel (ofSystem G.dualSystem) lab f₂ = loopSeen T bm m)
    (hm' : Modular.pointLabel (ofSystem G.dualSystem) lab s₁ = opposite (loopSeen T bm m))
    (hz' : Modular.pointLabel (ofSystem G.dualSystem) lab s₂ = loopSeen T bz z) (a b : T.Obj) :
    letI := B.braidedCategory
    letI := labelPairing (T := T) m
    (G.innerFamily act lab B σ s).app a b ≫
        (((eqToIso (congrArg (fun t => G.strings T act lab (.inr t)) q) ≪≫
            pairNetBundle w₁ hf hm ≪≫ (loopBackIso T bx x ⊗ᵢ loopIso T bm m)).hom ▷ a) ⊗ₘ
          ((eqToIso (congrArg (fun t => G.strings T act lab (.inr t)) q') ≪≫
            pairNetBundle w₂ hm' hz' ≪≫ (loopBackIso T bm m ⊗ᵢ loopIso T bz z)).hom ▷ b)) =
      (pairNetBundle (G.bundleWord_first_inner hact) hx hz ≪≫
          (loopBackIso T bx x ⊗ᵢ loopIso T bz z)).hom ▷ (a ⊗ b) ≫
        LocalModel.threeArc (simpleObj T (T.dual x)) (simpleObj T z) a b
          (Y := simpleObj T m) (Y' := simpleObj T (T.dual m)) := by
  subst q q'
  simp only [eqToIso_refl, Iso.refl_trans]
  obtain ⟨c₁, c₂, c⟩ := G.vertexChord_first_arc hact hs w₁ w₂
  have v₁ := (G.edge_legs σ s).1.symm ▸ w₁
  have v₂ := (G.edge_legs σ s).2.symm ▸ w₂
  have hR := G.bundleWord_first_root (hact s)
  have hn := (isCups_vertexCups (L := ofSystem G.dualSystem) (T := T) (lab := lab) (act := act)
    G.dualDir_isBranching (G.isRoot_inner σ s) (G.dualDir_inner_iff σ s) false).1
  simp only [vertexWord, cornerSheet, hR, v₁, v₂] at hn
  erw [G.cornerWord_first (hact s)] at hn
  have h := G.innerFamily_app_of lab B _ _ _ (netFamily_threeArc_loop B hR v₁ v₂
    (G.cornerWord_first (hact s)) hx hz hm c₁ c₂ c hf hm' hz' hn a b)
  simp only [← Iso.trans_assoc, G.pairNetBundle_cast lab (G.edge_legs σ _).1.symm,
    G.pairNetBundle_cast lab (G.edge_legs σ _).2.symm,
    G.pairNetBundle_cast lab (G.edge_root σ _).symm] at h
  exact h

/-- **The vertex without arc**: both strands stay on the first leg. -/
theorem innerFamily_first_keep (hs : G.pos σ = s) {t t' : Tri}
    (q : G.face σ (statePair (G.pos σ) s).1 = t) (q' : G.face σ (statePair (G.pos σ) s).2 = t')
    (w₁ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr t) = below [f₁, f₂])
    (w₂ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr t') = below [])
    (hf : Modular.pointLabel (ofSystem G.dualSystem) lab f₁ = opposite (loopSeen T bx x))
    (hz' : Modular.pointLabel (ofSystem G.dualSystem) lab f₂ = loopSeen T bz z) (a b : T.Obj) :
    letI := B.braidedCategory
    (G.innerFamily act lab B σ s).app a b ≫
        (((eqToIso (congrArg (fun t => G.strings T act lab (.inr t)) q) ≪≫
            pairNetBundle w₁ hf hz' ≪≫ (loopBackIso T bx x ⊗ᵢ loopIso T bz z)).hom ▷ a) ⊗ₘ
          ((eqToIso (congrArg (fun t => G.strings T act lab (.inr t)) q') ≪≫
            noneNetBundle T lab w₂).hom ▷ b)) =
      (pairNetBundle (G.bundleWord_first_inner hact) hx hz ≪≫
          (loopBackIso T bx x ⊗ᵢ loopIso T bz z)).hom ▷ (a ⊗ b) ≫
        LocalModel.keepLeft (simpleObj T (T.dual x) ⊗ simpleObj T z) a b := by
  subst q q'
  simp only [eqToIso_refl, Iso.refl_trans]
  obtain ⟨c₁, c₂⟩ := G.vertexChord_first_keep hact hs w₁
  have v₁ := (G.edge_legs σ s).1.symm ▸ w₁
  have v₂ := (G.edge_legs σ s).2.symm ▸ w₂
  have hR := G.bundleWord_first_root (hact s)
  have hn := (isCups_vertexCups (L := ofSystem G.dualSystem) (T := T) (lab := lab) (act := act)
    G.dualDir_isBranching (G.isRoot_inner σ s) (G.dualDir_inner_iff σ s) false).1
  simp only [vertexWord, cornerSheet, hR, v₁, v₂] at hn
  erw [G.cornerWord_first (hact s)] at hn
  have h := G.innerFamily_app_of lab B _ _ _ (netFamily_keepLeft_loop B hR v₁ v₂
    (G.cornerWord_first (hact s)) hx hz c₁ c₂ hf hz' hn a b)
  have h₂ : eqToIso (congrArg (G.strings T act lab) (G.edge_legs σ s).2.symm) ≪≫
      noneNetBundle T lab v₂ = noneNetBundle T lab w₂ :=
    (Iso.trans_assoc _ _ _).symm.trans (congrArg (· ≪≫ _) (eqToIso_trans _ _))
  simp only [← Iso.trans_assoc, G.pairNetBundle_cast lab (G.edge_legs σ _).1.symm,
    G.pairNetBundle_cast lab (G.edge_root σ _).symm, h₂] at h
  exact h

end

end Gluing

end LatticeConjectures.DualCellulation

namespace LatticeConjectures

open LatticeConjectures.Modular Skein.Splittings DualCellulation PreAbstractSimplicialComplex

noncomputable section

variable {Y : Type w} [TopologicalSpace Y] {τ : TriangulationB Y}
  {G : DualCellulation.Gluing (Tet.{u} τ) (Tri τ) (Edg τ)}
  [Fintype (Tet.{u} τ)] [DecidableEq (Tet.{u} τ)]
  {oτ : τ.Orientation 3} (hG : IsGluingOf τ oτ G) {v : Fin τ.numVertices}
  {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {act : G.Plaquette → Bool}
  (hact : ∀ p, act p = true ↔ (G.plaquetteEdge p).1.1 = v ∨ (G.plaquetteEdge p).1.2 = v)
  {ω : Edg τ → Bool} (j : EdgeAt v → M)
  (hω : ∀ (σ : Tet.{u} τ) (s : Bool) (y : LocalPoint),
    isExit (ofSystem G.dualSystem) (G.localPoint σ s y) =
      (ω (G.plaquetteEdge (pointCurve (ofSystem G.dualSystem) (G.localPoint σ s y))) !=
        localExit s y))

open Classical in
/-- **The factor of a tetrahedron at its first vertex** between two states, at junctions with
their labels, is the local model read through the bundles of the triangles. -/
theorem tetEntry_firstPlace (B : T.Braiding) (γ β : CraneYetter.State τ (splitIndex T))
    (σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) (hv : σ.1.1 = v)
    (hpos : G.pos ⟨σ⟩ = true ↔ oτ.sign (τ.ordTetrahedronEquiv σ) = 1)
    (h₀ : β.1 σ.face0 = γ.1 σ.face0)
    (J : ∀ t, Junction T (G.strings T act (flowLabels G v T ω j) (.inr t)))
    (x₃ : (G.strings T act (flowLabels G v T ω j) (.inr σ.face3) ⊗
      simpleObj T (γ.1 σ.face3)).carrier (β.1 σ.face3))
    (x₁ : (G.strings T act (flowLabels G v T ω j) (.inr σ.face1) ⊗
      simpleObj T (γ.1 σ.face1)).carrier (β.1 σ.face1))
    (x₂ : (G.strings T act (flowLabels G v T ω j) (.inr σ.face2) ⊗
      simpleObj T (γ.1 σ.face2)).carrier (β.1 σ.face2))
    (x₀ : (G.strings T act (flowLabels G v T ω j) (.inr σ.face0) ⊗
      simpleObj T (γ.1 σ.face0)).carrier (β.1 σ.face0))
    (k₃ : J σ.face3 = ⟨_, _, x₃⟩) (k₁ : J σ.face1 = ⟨_, _, x₁⟩)
    (k₂ : J σ.face2 = ⟨_, _, x₂⟩) (k₀ : J σ.face0 = ⟨_, _, x₀⟩) :
    G.tetEntry (netKernels (ofSystem G.dualSystem) act (flowLabels G v T ω j) B G.dualBranching)
        (stateCoupons T G hG.1 γ) (stateCoupons T G hG.1 β) ⟨σ⟩ J =
      orientedValue oτ β σ
        (modelTrace₀ B (j ⟨σ.face3.edge2, Or.inl hv⟩) (j ⟨σ.face3.edge1, Or.inl hv⟩)
          (j ⟨σ.face1.edge1, Or.inl hv⟩) (theoryCoupon (γ.2 σ))
          (component x₃ ≫ (lowTriangleBundle hG T j hω hact ⟨σ.face3, hv⟩).hom ▷ _)
          (component x₁ ≫ (lowTriangleBundle hG T j hω hact ⟨σ.face1, hv⟩).hom ▷ _)
          ((lowTriangleBundle hG T j hω hact ⟨σ.face2, hv⟩).inv ▷ _ ≫ coordinate x₂)
          (theoryCouponDual (castIndex (ι := splitIndex T) rfl rfl rfl h₀ (β.2 σ)))) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  let lab := flowLabels G v T ω j
  let ex : EdgeAt v := ⟨σ.face3.edge2, Or.inl hv⟩
  let em : EdgeAt v := ⟨σ.face3.edge1, Or.inl hv⟩
  let ez : EdgeAt v := ⟨σ.face1.edge1, Or.inl hv⟩
  let _ := labelPairing (T := T) (j em)
  have hsel : ∀ s y, act (pointCurve (ofSystem G.dualSystem) (G.localPoint ⟨σ⟩ s y)) =
      avoidsPlace 0 (G.pos ⟨σ⟩) s y := fun s y => act_localPoint hG hact (k := 0) hv s y
  have hf := congrFun (hG.1 ⟨σ⟩)
  have w₀ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr σ.face0) = below [] :=
    bundleWord_triangle_off hG hact (hv.symm.trans_lt σ.2.1).ne'
      (hv.symm.trans_lt (σ.2.1.trans σ.2.2.1)).ne'
      (hv.symm.trans_lt (σ.2.1.trans (σ.2.2.1.trans σ.2.2.2.1))).ne'
  let P : Fin 4 → T.Obj := ![𝟙_ T.Obj,
    simpleObj T (T.dual (j em)) ⊗ simpleObj T (j ez),
    simpleObj T (T.dual (j ex)) ⊗ simpleObj T (j ez),
    simpleObj T (T.dual (j ex)) ⊗ simpleObj T (j em)]
  let e : ∀ i, G.strings T act lab (.inr (![σ.face0, σ.face1, σ.face2, σ.face3] i)) ≅ P i
    | 0 => noneNetBundle T lab w₀
    | 1 => lowTriangleBundle hG T j hω hact ⟨σ.face1, hv⟩
    | 2 => lowTriangleBundle hG T j hω hact ⟨σ.face2, hv⟩
    | 3 => lowTriangleBundle hG T j hω hact ⟨σ.face3, hv⟩
  have hlow := (isUnitaryIso_triangleBundles hG T (j := j) hω hact).1
  have he : ∀ i, IsUnitaryIso (e i)
    | 0 => isUnitaryIso_noneNetBundle w₀
    | 1 => hlow _
    | 2 => hlow _
    | 3 => hlow _
  let f : Fin 4 → Tri τ := ![σ.face0, σ.face1, σ.face2, σ.face3]
  let N : ∀ b, (simpleObj T (T.dual (j ex)) ⊗ simpleObj T (j ez)) ⊗
      (simpleObj T (γ.1 (f (Gluing.sidePair b).1)) ⊗
        simpleObj T (γ.1 (f (Gluing.sidePair b).2))) ⟶
        (P (Gluing.sidePair b).1 ⊗ simpleObj T (γ.1 (f (Gluing.sidePair b).1))) ⊗
          (P (Gluing.sidePair b).2 ⊗ simpleObj T (γ.1 (f (Gluing.sidePair b).2)))
    | true => LocalModel.threeArc (simpleObj T (T.dual (j ex))) (simpleObj T (j ez)) _ _
        (Y := simpleObj T (j em)) (Y' := simpleObj T (T.dual (j em)))
    | false => LocalModel.keepLeft (simpleObj T (T.dual (j ex)) ⊗ simpleObj T (j ez)) _ _
  -- the strands of the triangles and of the inner edge
  have h₁ := trianglePoints_low hG T j hω hact σ.face1 hv
  have h₂ := trianglePoints_low hG T j hω hact σ.face2 hv
  have h₃ := trianglePoints_low hG T j hω hact σ.face3 hv
  have hI := G.pointLabel_first_inner hsel (lab := lab)
    ((congrArg (fun t => bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr t)) (hf 2)).trans
      h₂.1)
  have hx : Modular.pointLabel (ofSystem G.dualSystem) lab
      (G.localPoint ⟨σ⟩ false (lowPoint 0 2)) = opposite (edgePoint T ω j ex) :=
    hI.1.trans h₂.2.1
  have hz : Modular.pointLabel (ofSystem G.dualSystem) lab
      (G.localPoint ⟨σ⟩ false (lowPoint 0 1)) = edgePoint T ω j ez := hI.2.trans h₂.2.2
  let e₀ := pairNetBundle (G.bundleWord_first_inner hsel) hx hz ≪≫
    (loopBackIso T _ (j ex) ⊗ᵢ loopIso T _ (j ez))
  have he₀ : IsUnitaryIso e₀ := (isUnitaryIso_pairNetBundle _ _ _).trans
    (isUnitaryIso_tensorIso (adjointHom_loopBackIso _ _) (adjointHom_loopIso _ _))
  refine (tetEntry_eq_orientedValue hG.1
    (netKernels (ofSystem G.dualSystem) act lab B G.dualBranching) γ β ⟨σ⟩ hpos
    (fun s => G.innerFamily act lab B ⟨σ⟩ s) (G.vertexKernel_netKernels lab B ⟨σ⟩)
    he₀ he N (fun s => ?_) J x₃ x₁ x₂ x₀ k₃ k₁ k₂ k₀).trans
    (congrArg (orientedValue oτ β σ) ?_)
  · have arc := fun hs q q' => G.innerFamily_first_arc B hsel hx hz (s := s) hs q q' h₃.1 h₁.1
      h₃.2.1 h₃.2.2 h₁.2.1 h₁.2.2
      (simpleObj T (γ.1 (f (statePair (G.pos ⟨σ⟩) s).1)))
      (simpleObj T (γ.1 (f (statePair (G.pos ⟨σ⟩) s).2)))
    have keep := fun hs q q' => G.innerFamily_first_keep B hsel hx hz (s := s) hs q q' h₂.1 w₀
      h₂.2.1 h₂.2.2
      (simpleObj T (γ.1 (f (statePair (G.pos ⟨σ⟩) s).1)))
      (simpleObj T (γ.1 (f (statePair (G.pos ⟨σ⟩) s).2)))
    revert arc keep
    generalize G.innerFamily act lab B ⟨σ⟩ s = A
    revert A
    generalize G.pos ⟨σ⟩ = pos
    intro A arc keep
    cases pos <;> cases s
    exacts [keep rfl (hf 2) (hf 0), arc rfl (hf 3) (hf 1), arc rfl (hf 3) (hf 1),
      keep rfl (hf 2) (hf 0)]
  · have key : ∀ {c : M} (h : c = γ.1 σ.face0)
        (x₀ : (G.strings T act lab (.inr σ.face0) ⊗ simpleObj T (γ.1 σ.face0)).carrier c),
        ((noneNetBundle T lab w₀).inv ▷ simpleObj T (γ.1 σ.face0) ≫ coordinate x₀) =
          (λ_ (simpleObj T (γ.1 σ.face0))).hom ≫ eqToHom (congrArg (simpleObj T) h.symm) := by
      rintro c rfl x₀
      exact (whiskerRight_noneNetBundle_coordinate w₀ x₀).trans (Category.comp_id _).symm
    exact qtrace_firstShapes B h₀ (theoryCoupon (γ.2 σ)) _ _ _ (key h₀ x₀) (β.2 σ)

end

end LatticeConjectures
