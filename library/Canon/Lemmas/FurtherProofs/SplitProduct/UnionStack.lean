/-
Stacks of unions, and unions of the same parts.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.FoamUnion
import Canon.Lemmas.LinkPoly.FoamEvaluation.MovedFoamClass
import Canon.Lemmas.LinkPoly.FoamEvaluation.EmptyFoam

/-!
# Stacks of unions

Unions stack to a union of the stacks when the webs between them have no common points, and two
unions of the same two foams are relabellings of each other, so two such unions into a web that
agree in its plane have one class.

* `FurtherProofs.SplitProduct.Union.stack`: the stack of two unions.
* `FurtherProofs.SplitProduct.Union.moveL`: the parts of a union may be moved.
* `FurtherProofs.SplitProduct.foamClass_eq_of_unions`: unions of the same parts have one class.
-/

namespace FurtherProofs.SplitProduct

open GlFoam GlFoam.Triangulation

variable {α β γ δ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- The foam `F'` is `F` moved: the same triangles, the vertices moved by an injective map. -/
structure Move (F' : Foam β) (F : Foam α) where
  /-- The renaming of the triangles. -/
  tri : Fin F.numTriangles ≃ Fin F'.numTriangles
  /-- The map of the vertices. -/
  point : α → β
  /-- The foam sits in the moved one. -/
  trans : IsTransport F.vertex F.prev F'.vertex F'.prev tri point
  /-- The thicknesses are kept. -/
  thickness : ∀ t, F'.thickness (F'.facet (tri t)) = F.thickness (F.facet t)

namespace Move

variable {F' : Foam β} {F : Foam α} (m : Move F' F)

/-- A move as a relabelling. -/
def relabelling : F.Relabelling F' where
  tri := m.tri
  point := m.point
  shift _ := 0
  injOn := m.trans.inj_point.injOn
  vertex_eq t k := by rw [add_zero]; exact m.trans.vertex_eq t k
  next_eq s := by simpa using m.trans.next_eq s
  thickness_eq := m.thickness

theorem mem_points {v : β} (hv : v ∈ points F'.vertex) : ∃ w ∈ points F.vertex, m.point w = v := by
  obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨a, rfl⟩ := m.tri.surjective t
  exact ⟨_, vertex_mem_points _ a k, (m.trans.vertex_eq a k).symm⟩

end Move

/-- A moved foam has the decorations of the foam: the products of decorations agree. -/
def Move.Keeps {F' : DecoratedFoam β} {F : DecoratedFoam α} (m : Move F'.toFoam F.toFoam) : Prop :=
  ∀ (N : ℕ) (c : Colouring N F.toFoam),
    F'.numerator (m.relabelling.colouringEquiv N c) = F.numerator c

namespace Union

variable {W : Foam γ} {F : Foam α} {G : Foam β} (U : Union W F G)

/-- A union of moved foams is a union of the foams. -/
def moveL {F₀ : Foam δ} (m : Move F F₀) : Union W F₀ G where
  left := U.left ∘ m.tri
  right := U.right
  pointL := U.pointL ∘ m.point
  pointR := U.pointR
  transL := ⟨U.transL.inj_index.comp m.tri.injective, U.transL.inj_point.comp m.trans.inj_point,
    fun t k => by rw [Function.comp_apply, U.transL.vertex_eq, m.trans.vertex_eq]; rfl,
    fun s => by
      rw [Function.comp_apply, U.transL.next_eq (m.tri s.1, s.2), m.trans.next_eq]; rfl⟩
  transR := U.transR
  thicknessL t := (U.thicknessL _).trans (m.thickness t)
  thicknessR := U.thicknessR
  cover t := (U.cover t).imp_left fun ⟨a, ha⟩ => ⟨m.tri.symm a, by simp [ha]⟩
  apart v hv w hw := by
    refine U.apart _ ?_ w hw
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    rw [← m.trans.vertex_eq]
    exact vertex_mem_points _ _ _

/-- A union of moved foams is a union of the foams, on the other side. -/
def moveR {G₀ : Foam δ} (m : Move G G₀) : Union W F G₀ := (U.symm.moveL m).symm

theorem mem_points {x : γ} (hx : x ∈ points W.vertex) :
    (∃ v ∈ points F.vertex, U.pointL v = x) ∨ ∃ w ∈ points G.vertex, U.pointR w = x := by
  obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hx
  rcases U.cover t with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact Or.inl ⟨_, vertex_mem_points _ a k, (U.transL.vertex_eq a k).symm⟩
  · exact Or.inr ⟨_, vertex_mem_points _ b k, (U.transR.vertex_eq b k).symm⟩

open Classical in
/-- Where a point of one union of two foams lies in another union of them. -/
noncomputable def pointMap {W' : Foam δ} [Inhabited δ] (U' : Union W' F G) (x : γ) : δ :=
  if h : ∃ v ∈ points F.vertex, U.pointL v = x then U'.pointL h.choose
  else if h : ∃ w ∈ points G.vertex, U.pointR w = x then U'.pointR h.choose else default

theorem pointMap_pointL {W' : Foam δ} [Inhabited δ] (U' : Union W' F G) {v : α}
    (hv : v ∈ points F.vertex) : U.pointMap U' (U.pointL v) = U'.pointL v := by
  have h : ∃ u ∈ points F.vertex, U.pointL u = U.pointL v := ⟨v, hv, rfl⟩
  rw [pointMap, dif_pos h, U.transL.inj_point h.choose_spec.2]

theorem pointMap_pointR {W' : Foam δ} [Inhabited δ] (U' : Union W' F G) {w : β}
    (hw : w ∈ points G.vertex) : U.pointMap U' (U.pointR w) = U'.pointR w := by
  have h0 : ¬ ∃ u ∈ points F.vertex, U.pointL u = U.pointR w := fun ⟨u, hu, e⟩ =>
    U.apart u hu w hw e
  have h : ∃ u ∈ points G.vertex, U.pointR u = U.pointR w := ⟨w, hw, rfl⟩
  rw [pointMap, dif_neg h0, dif_pos h, U.transR.inj_point h.choose_spec.2]

/-- Two unions of the same foams are relabellings of each other. -/
noncomputable def relabelling {W' : Foam δ} [Inhabited δ] (U' : Union W' F G) :
    W.Relabelling W' where
  tri := U.tri.symm.trans U'.tri
  point := U.pointMap U'
  shift _ := 0
  injOn := by
    intro x hx y hy e
    rcases U.mem_points hx with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;>
      rcases U.mem_points hy with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · rw [U.pointMap_pointL U' hv, U.pointMap_pointL U' hw] at e
      rw [U'.transL.inj_point e]
    · rw [U.pointMap_pointL U' hv, U.pointMap_pointR U' hw] at e
      exact absurd e (U'.apart v hv w hw)
    · rw [U.pointMap_pointR U' hv, U.pointMap_pointL U' hw] at e
      exact absurd e.symm (U'.apart w hw v hv)
    · rw [U.pointMap_pointR U' hv, U.pointMap_pointR U' hw] at e
      rw [U'.transR.inj_point e]
  vertex_eq t k := by
    obtain ⟨a | b, rfl⟩ := U.tri.surjective t <;>
      rw [Equiv.trans_apply, Equiv.symm_apply_apply, add_zero]
    · rw [tri_inl, tri_inl, U.transL.vertex_eq, U'.transL.vertex_eq,
        U.pointMap_pointL U' (vertex_mem_points _ a k)]
    · rw [tri_inr, tri_inr, U.transR.vertex_eq, U'.transR.vertex_eq,
        U.pointMap_pointR U' (vertex_mem_points _ b k)]
  next_eq := by
    rintro ⟨t, k⟩
    simp only [add_zero]
    obtain ⟨a | b, rfl⟩ := U.tri.surjective t <;>
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    · rw [tri_inl, tri_inl, U.transL.next_eq (a, k), U'.transL.next_eq (a, k)]
      simp only [← tri_inl, Equiv.symm_apply_apply]
    · rw [tri_inr, tri_inr, U.transR.next_eq (b, k), U'.transR.next_eq (b, k)]
      simp only [← tri_inr, Equiv.symm_apply_apply]
  thickness_eq t := by
    obtain ⟨a | b, rfl⟩ := U.tri.surjective t <;>
      rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    · rw [tri_inl, tri_inl, U.thicknessL, U'.thicknessL]
    · rw [tri_inr, tri_inr, U.thicknessR, U'.thicknessR]

theorem colL_relabelling {W' : Foam δ} [Inhabited δ] (U' : Union W' F G) {N : ℕ}
    (c : Colouring N W) :
    U'.colL ((U.relabelling U').colouringEquiv N c) = U.colL c := by
  refine Colouring.ext_pigments fun t => ?_
  rw [pigments_colL, pigments_colL]
  have h := (U.relabelling U').pigments_colouringEquiv c (U.left t)
  rwa [show (U.relabelling U').tri (U.left t) = U'.left t by
    show U'.tri (U.tri.symm (U.left t)) = _
    rw [← tri_inl, Equiv.symm_apply_apply, tri_inl]] at h

theorem colR_relabelling {W' : Foam δ} [Inhabited δ] (U' : Union W' F G) {N : ℕ}
    (c : Colouring N W) :
    U'.colR ((U.relabelling U').colouringEquiv N c) = U.colR c := by
  refine Colouring.ext_pigments fun t => ?_
  rw [pigments_colR, pigments_colR]
  have h := (U.relabelling U').pigments_colouringEquiv c (U.right t)
  rwa [show (U.relabelling U').tri (U.right t) = U'.right t by
    show U'.tri (U.tri.symm (U.right t)) = _
    rw [← tri_inr, Equiv.symm_apply_apply, tri_inr]] at h

end Union

section Decorated

variable {W : DecoratedFoam γ} {F : DecoratedFoam α} {G : DecoratedFoam β}

/-- Multiplying decorations survive moves of the first part. -/
theorem Union.Multiplies.moveL {U : Union W.toFoam F.toFoam G.toFoam} (hU : U.Multiplies)
    {F₀ : DecoratedFoam δ} {m : Move F.toFoam F₀.toFoam} (hm : m.Keeps) :
    (U.moveL m).Multiplies := by
  intro N c
  rw [hU N c]
  congr 1
  rw [← hm N]
  congr 1
  refine Colouring.ext_pigments fun t => ?_
  obtain ⟨a, rfl⟩ := m.tri.surjective t
  rw [pigments_colL]
  exact ((m.relabelling.pigments_colouringEquiv ((U.moveL m).colL c) a).trans
    (pigments_colL _ c a)).symm

theorem Union.Multiplies.symm {U : Union W.toFoam F.toFoam G.toFoam} (hU : U.Multiplies) :
    U.symm.Multiplies := fun N c => (hU N c).trans (mul_comm _ _)

/-- Multiplying decorations survive moves of the second part. -/
theorem Union.Multiplies.moveR {U : Union W.toFoam F.toFoam G.toFoam} (hU : U.Multiplies)
    {G₀ : DecoratedFoam δ} {m : Move G.toFoam G₀.toFoam} (hm : m.Keeps) :
    (U.moveR m).Multiplies :=
  (hU.symm.moveL hm).symm

end Decorated

/-- The map of the vertices is the identity on both parts. -/
def Union.IsPlaced {W F G : Foam α} (U : Union W F G) : Prop :=
  U.pointL = id ∧ U.pointR = id

variable {Γ₀ Γ₁ Γ₂ Δ₀ Δ₁ Δ₂ Θ₀ Θ₁ Θ₂ : PlaneWeb}

/-- The two webs have no end point in common. -/
def ApartWebs (Γ Δ : PlaneWeb) : Prop :=
  ∀ p, Nonempty (Γ.SegmentsAt p) → Nonempty (Δ.SegmentsAt p) → False

/-- A map of stacked triangles by maps of the two storeys. -/
def stackIndex {a b a' b' : ℕ} (f : Fin a → Fin a') (g : Fin b → Fin b') :
    Fin (a + b) → Fin (a' + b') :=
  Fin.append (fun t => Fin.castAdd b' (f t)) fun t => Fin.natAdd a' (g t)

@[simp]
theorem stackIndex_castAdd {a b a' b' : ℕ} (f : Fin a → Fin a') (g : Fin b → Fin b') (t : Fin a) :
    stackIndex f g (Fin.castAdd b t) = Fin.castAdd b' (f t) :=
  Fin.append_left _ _ _

@[simp]
theorem stackIndex_natAdd {a b a' b' : ℕ} (f : Fin a → Fin a') (g : Fin b → Fin b') (t : Fin b) :
    stackIndex f g (Fin.natAdd a t) = Fin.natAdd a' (g t) :=
  Fin.append_right _ _ _

theorem stackIndex_injective {a b a' b' : ℕ} {f : Fin a → Fin a'} {g : Fin b → Fin b'}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (stackIndex f g) := by
  intro x y e
  induction x using Fin.addCases <;> induction y using Fin.addCases <;>
    simp only [stackIndex_castAdd, stackIndex_natAdd, Fin.ext_iff, Fin.val_castAdd,
      Fin.val_natAdd] at e ⊢
  · exact Fin.val_eq_of_eq (hf (Fin.ext e))
  · omega
  · omega
  · have := Fin.val_eq_of_eq (hg (Fin.ext (Nat.add_left_cancel e)))
    omega

variable {W : FoamBetween Θ₀ Θ₁} {H : FoamBetween Θ₁ Θ₂} {F : FoamBetween Γ₀ Γ₁}
  {P : FoamBetween Γ₁ Γ₂} {G : FoamBetween Δ₀ Δ₁} {Q : FoamBetween Δ₁ Δ₂}

/-- Two foams that sit in two others stack to one that sits in their stack. -/
theorem isTransport_stack {f : Fin F.numTriangles → Fin W.numTriangles}
    {g : Fin P.numTriangles → Fin H.numTriangles}
    (hf : IsTransport F.vertex F.prev W.vertex W.prev f id)
    (hg : IsTransport P.vertex P.prev H.vertex H.prev g id) :
    IsTransport (F.stackVertex P) (F.stackNext P) (W.stackVertex H) (W.stackNext H)
      (stackIndex f g) id := by
  refine ⟨stackIndex_injective hf.inj_index hg.inj_index, Function.injective_id, fun t k => ?_,
    fun s => ?_⟩
  · induction t using Fin.addCases <;>
      simp [FoamBetween.stackVertex, hf.vertex_eq, hg.vertex_eq]
  · obtain ⟨t, k⟩ := s
    induction t using Fin.addCases with
    | left t =>
      rw [stackIndex_castAdd, W.stackNext_lowerSide H (_, k), F.stackNext_lowerSide P (t, k),
        hf.next_eq (t, k)]
      simp
    | right t =>
      rw [stackIndex_natAdd, W.stackNext_upperSide H (_, k), F.stackNext_upperSide P (t, k),
        hg.next_eq (t, k)]
      simp

/-- **Unions stack.** -/
def Union.stack (U : Union W.toFoam F.toFoam G.toFoam) (V : Union H.toFoam P.toFoam Q.toFoam)
    (hU : U.IsPlaced) (hV : V.IsPlaced) (hmid : ApartWebs Γ₁ Δ₁) :
    Union (W.stack H).toFoam (F.stack P).toFoam (G.stack Q).toFoam where
  left := stackIndex U.left V.left
  right := stackIndex U.right V.right
  pointL := id
  pointR := id
  transL := isTransport_stack (hU.1 ▸ U.transL) (hV.1 ▸ V.transL)
  transR := isTransport_stack (hU.2 ▸ U.transR) (hV.2 ▸ V.transR)
  thicknessL t := by
    change Fin (F.numTriangles + P.numTriangles) at t
    induction t using Fin.addCases with
    | left t =>
      rw [stackIndex_castAdd, W.stack_thickness_castAdd H, U.thicknessL, F.stack_thickness_castAdd P]
    | right t =>
      rw [stackIndex_natAdd, W.stack_thickness_natAdd H, V.thicknessL, F.stack_thickness_natAdd P]
  thicknessR t := by
    change Fin (G.numTriangles + Q.numTriangles) at t
    induction t using Fin.addCases with
    | left t =>
      rw [stackIndex_castAdd, W.stack_thickness_castAdd H, U.thicknessR, G.stack_thickness_castAdd Q]
    | right t =>
      rw [stackIndex_natAdd, W.stack_thickness_natAdd H, V.thicknessR, G.stack_thickness_natAdd Q]
  cover t := by
    rcases W.stack_cover H t with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rcases U.cover a with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨Fin.castAdd _ b, stackIndex_castAdd _ _ b⟩
      · exact Or.inr ⟨Fin.castAdd _ b, stackIndex_castAdd _ _ b⟩
    · rcases V.cover a with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨Fin.natAdd _ b, stackIndex_natAdd _ _ b⟩
      · exact Or.inr ⟨Fin.natAdd _ b, stackIndex_natAdd _ _ b⟩
  apart v hv w hw e := by
    obtain rfl : v = w := e
    obtain ⟨⟨t, k⟩, -, ht⟩ := Finset.mem_image.1 hv
    obtain ⟨⟨s, l⟩, -, hs⟩ := Finset.mem_image.1 hw
    subst ht
    change G.stackVertex Q s l = F.stackVertex P t k at hs
    change Fin (F.numTriangles + P.numTriangles) at t
    change Fin (G.numTriangles + Q.numTriangles) at s
    induction t using Fin.addCases with
    | left t =>
      induction s using Fin.addCases with
      | left s =>
        simp only [FoamBetween.stackVertex, Fin.append_left] at hs
        exact U.apart _ (vertex_mem_points _ t k) _ (vertex_mem_points _ s l)
          (by rw [hU.1, hU.2]; exact (lowerHalf_injective hs).symm)
      | right s =>
        simp only [FoamBetween.stackVertex, Fin.append_left, Fin.append_right] at hs
        obtain ⟨a, b, c⟩ :=
          FoamBetween.heights_of_lowerHalf_eq (F.height_mem t k) (Q.height_mem s l) hs.symm
        exact hmid _ (F.nonempty_segmentsAt a) (c ▸ Q.nonempty_segmentsAt_lower b)
    | right t =>
      induction s using Fin.addCases with
      | left s =>
        simp only [FoamBetween.stackVertex, Fin.append_left, Fin.append_right] at hs
        obtain ⟨a, b, c⟩ :=
          FoamBetween.heights_of_lowerHalf_eq (G.height_mem s l) (P.height_mem t k) hs
        exact hmid _ (c ▸ P.nonempty_segmentsAt_lower b) (c.symm ▸ G.nonempty_segmentsAt a)
      | right s =>
        simp only [FoamBetween.stackVertex, Fin.append_right] at hs
        exact V.apart _ (vertex_mem_points _ t k) _ (vertex_mem_points _ s l)
          (by rw [hV.1, hV.2]; exact (upperHalf_injective hs).symm)

theorem Union.isPlaced_stack (U : Union W.toFoam F.toFoam G.toFoam)
    (V : Union H.toFoam P.toFoam Q.toFoam) (hU : U.IsPlaced) (hV : V.IsPlaced)
    (hmid : ApartWebs Γ₁ Δ₁) : (U.stack V hU hV hmid).IsPlaced :=
  ⟨rfl, rfl⟩

theorem Union.multiplies_stack {U : Union W.toFoam F.toFoam G.toFoam}
    {V : Union H.toFoam P.toFoam Q.toFoam} (hU : U.IsPlaced) (hV : V.IsPlaced)
    (hmid : ApartWebs Γ₁ Δ₁) (hUm : U.Multiplies) (hVm : V.Multiplies) :
    Union.Multiplies (W := (W.stack H).toDecoratedFoam) (F := (F.stack P).toDecoratedFoam)
      (G := (G.stack Q).toDecoratedFoam) (U.stack V hU hV hmid) := by
  intro N c
  rw [W.numerator_stack H, F.numerator_stack P, G.numerator_stack Q, hUm, hVm]
  have e1 : U.colL (W.lowerColouring H c) = F.lowerColouring P ((U.stack V hU hV hmid).colL c) :=
    Colouring.ext_pigments fun t =>
      congrArg c.pigments (stackIndex_castAdd _ _ t).symm
  have e2 : U.colR (W.lowerColouring H c) = G.lowerColouring Q ((U.stack V hU hV hmid).colR c) :=
    Colouring.ext_pigments fun t =>
      congrArg c.pigments (stackIndex_castAdd _ _ t).symm
  have e3 : V.colL (W.upperColouring H c) = F.upperColouring P ((U.stack V hU hV hmid).colL c) :=
    Colouring.ext_pigments fun t =>
      congrArg c.pigments (stackIndex_natAdd _ _ t).symm
  have e4 : V.colR (W.upperColouring H c) = G.upperColouring Q ((U.stack V hU hV hmid).colR c) :=
    Colouring.ext_pigments fun t =>
      congrArg c.pigments (stackIndex_natAdd _ _ t).symm
  rw [e1, e2, e3, e4]
  exact mul_mul_mul_comm _ _ _ _

/-- **Unions of the same parts have one class**, when they agree in the plane of the web and
nothing else of them is moved into it. -/
theorem foamClass_eq_of_unions {Γ : PlaneWeb} {W W' : FoamBetween PlaneWeb.empty Γ}
    {F : DecoratedFoam α} {G : DecoratedFoam β}
    {U : Union W.toFoam F.toFoam G.toFoam} {U' : Union W'.toFoam F.toFoam G.toFoam}
    (hU : U.Multiplies) (hU' : U'.Multiplies)
    (hL : ∀ v ∈ points F.vertex, ((U.pointL v).2 = 1 → U'.pointL v = U.pointL v) ∧
      ((U.pointL v).2 < 1 → (U'.pointL v).2 < 1))
    (hR : ∀ w ∈ points G.vertex, ((U.pointR w).2 = 1 → U'.pointR w = U.pointR w) ∧
      ((U.pointR w).2 < 1 → (U'.pointR w).2 < 1))
    (N : ℕ) (k : Type) [CommRing k] :
    StateSpace.foamClass N k W' = StateSpace.foamClass N k W := by
  refine StateSpace.foamClass_moved N k (U.relabelling U') (fun v hv h => ?_) (fun v hv h => ?_)
    fun c => ?_
  · rcases U.mem_points hv with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact (U.pointMap_pointL U' ha).trans ((hL a ha).1 h)
    · exact (U.pointMap_pointR U' ha).trans ((hR a ha).1 h)
  · rcases U.mem_points hv with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · show (U.pointMap U' _).2 < 1
      rw [U.pointMap_pointL U' ha]
      exact (hL a ha).2 h
    · show (U.pointMap U' _).2 < 1
      rw [U.pointMap_pointR U' ha]
      exact (hR a ha).2 h
  · rw [hU', hU, U.colL_relabelling, U.colR_relabelling]

/-- A moved foam has the class of the foam. -/
theorem foamClass_eq_of_move {Γ : PlaneWeb} {F F' : FoamBetween PlaneWeb.empty Γ}
    {m : Move F'.toFoam F.toFoam} (hm : m.Keeps)
    (hfix : ∀ v ∈ points F.vertex, v.2 = 1 → m.point v = v)
    (hlow : ∀ v ∈ points F.vertex, v.2 < 1 → (m.point v).2 < 1) (N : ℕ) (k : Type) [CommRing k] :
    StateSpace.foamClass N k F' = StateSpace.foamClass N k F :=
  StateSpace.foamClass_moved N k m.relabelling hfix hlow fun c => hm N c

/-- The triangles of a foam stacked on the empty foam. -/
noncomputable def squeezeIndex (G : FoamBetween PlaneWeb.empty Γ₁) :
    Fin G.numTriangles ≃ Fin (Witness.emptyBetween.stack G).numTriangles where
  toFun := Fin.natAdd Witness.emptyBetween.numTriangles
  invFun := Fin.addCases (fun t => t.elim0) id
  left_inv t := Fin.addCases_right _
  right_inv t := by
    change Fin (Witness.emptyBetween.numTriangles + G.numTriangles) at t
    induction t using Fin.addCases with
    | left t => exact t.elim0
    | right t => exact congrArg _ (Fin.addCases_right _)

/-- A foam stacked on the empty foam is the foam squeezed into the upper half. -/
noncomputable def squeezeMove (G : FoamBetween PlaneWeb.empty Γ₁) :
    Move (Witness.emptyBetween.stack G).toFoam G.toFoam where
  tri := squeezeIndex G
  point := upperHalf
  trans := ⟨Equiv.injective _, upperHalf_injective,
    fun t k => congrFun (Witness.emptyBetween.stackVertex_natAdd G t) k,
    fun s => Witness.emptyBetween.stackNext_upperSide G s⟩
  thickness t := Witness.emptyBetween.stack_thickness_natAdd G t

theorem keeps_squeezeMove (G : FoamBetween PlaneWeb.empty Γ₁) :
    Move.Keeps (F' := (Witness.emptyBetween.stack G).toDecoratedFoam)
      (F := G.toDecoratedFoam) (squeezeMove G) := by
  intro N c
  rw [Witness.emptyBetween.numerator_stack G]
  have : IsEmpty (Facet Witness.emptyBetween.vertex) := ⟨by rintro ⟨t⟩; exact t.elim0⟩
  have h1 : ∀ x, Witness.emptyBetween.numerator (N := N) x = 1 := fun x => by
    unfold DecoratedFoam.numerator
    exact Finset.prod_eq_one fun f _ => isEmptyElim f
  rw [h1, one_mul]
  congr 1
  refine Colouring.ext_pigments fun t => ?_
  exact (squeezeMove G).relabelling.pigments_colouringEquiv c t

end FurtherProofs.SplitProduct
