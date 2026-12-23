/-
The nets at the last place of a tetrahedron.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualFamilies
import Canon.Lemmas.LatticeConjectures.CraneYetter.IdleFace
import Canon.Lemmas.LatticeConjectures.CraneYetter.LoopShapes
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageHentry
import Canon.Lemmas.LatticeConjectures.CraneYetter.TetrahedronValue

/-!
# The last place of a tetrahedron

At a tetrahedron whose highest vertex is selected, the strands of one vertex pass into the second
leg under the first and the other vertex has an arc between its legs, so the factor of the
tetrahedron is the local model of the last place.

## Main results

* `LatticeConjectures.Modular.netFamily_fuseRight_loop`: the first shape on labels.
* `LatticeConjectures.tetEntry_fourthPlace`: the factor of such a tetrahedron.
* `LatticeConjectures.DualCellulation.stageTetEntry_fourthPlace`: the same between two states that
  agree off the vertex.
-/

open CategoryTheory MonoidalCategory BraidedCategory FusionTheory CombinatorialMapB

universe v u w

namespace LatticeConjectures.LocalModel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The strands pushed under the first leg may be changed before or after. -/
theorem fuseRight_naturality {Z Z' : C} (f : Z ⟶ Z') (a b : C) :
    ((𝟙 (𝟙_ C) ▷ a) ⊗ₘ (f ▷ b)) ≫ fuseRight Z' a b = fuseRight Z a b ≫ f ▷ (a ⊗ b) := by
  simp only [fuseRight]
  calc
    _ = 𝟙 _ ⊗≫ (a ◁ f ≫ (β_ a Z').hom) ▷ b ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((β_ a Z).hom ≫ f ▷ a) ▷ b ⊗≫ 𝟙 _ := by rw [braiding_naturality_right]
    _ = _ := by monoidal

end LatticeConjectures.LocalModel

namespace LatticeConjectures.Modular

open LocalModel

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

noncomputable section

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {Pq : Type*} {L : PlaquetteCurves Γ Pq} {act : Pq → Bool} {dir : E → D} {lab : Pq → M}
  {x₁ x₂ s₁ s₂ : Γ.SidePoint L.mid L.corner} {bx bz : Bool} {x z : M} {d : D} {out : Bool}

/-- **Strands of two loops from the root into the second leg, under the first.** -/
theorem netFamily_fuseRight_loop (hR : bundleWord L act dir (Γ.edge d) = below [x₁, x₂])
    (h₁ : bundleWord L act dir (Γ.edge (Γ.firstLeg dir d)) = below [])
    (h₂ : bundleWord L act dir (Γ.edge (Γ.secondLeg dir d)) = below [s₁, s₂])
    (hC : cornerWord L act d out = fun _ => [])
    (hx : pointLabel L lab x₁ = opposite (loopSeen T bx x))
    (hz : pointLabel L lab x₂ = loopSeen T bz z)
    (c₁ : vertexChord L out (joinPoint x₁) = s₁) (c₂ : vertexChord L out (joinPoint x₂) = s₂)
    (hs₁ : pointLabel L lab s₁ = opposite (loopSeen T bx x))
    (hs₂ : pointLabel L lab s₂ = loopSeen T bz z)
    (hl : [joinPoint x₂, joinPoint x₁, s₁, s₂].Nodup) (a b : T.Obj) :
    letI := B.braidedCategory
    (netFamily L act dir lab B d out).app a b ≫
        (((noneNetBundle T lab h₁).hom ▷ a) ⊗ₘ
          ((pairNetBundle h₂ hs₁ hs₂ ≪≫ (loopBackIso T bx x ⊗ᵢ loopIso T bz z)).hom ▷ b)) =
      (pairNetBundle hR hx hz ≪≫ (loopBackIso T bx x ⊗ᵢ loopIso T bz z)).hom ▷ (a ⊗ b) ≫
        adjointHom (fuseRight (simpleObj T (T.dual x) ⊗ simpleObj T z) a b) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  simp only [Iso.trans_hom, tensorIso_hom, comp_whiskerRight, Category.assoc]
  have h := congrArg adjointHom
    (fuseRight_naturality ((loopBackIso T bx x).inv ⊗ₘ (loopIso T bz z).inv) a b)
  simp only [adjointHom_comp, adjointHom_tensorHom, adjointHom_whiskerRight, adjointHom_id,
    ← adjointHom_loopBackIso, ← adjointHom_loopIso, adjointHom_adjointHom] at h
  rw [← h, ← reassoc_of% netFamily_fuseRight B hR h₁ h₂ hC hx hz c₁ c₂ hs₁ hs₂ hl a b,
    tensorHom_comp_tensorHom, id_whiskerRight, Category.comp_id]

end

end LatticeConjectures.Modular

namespace LatticeConjectures.DualCellulation.Gluing

open LatticeConjectures.Modular

noncomputable section

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {Tet : Type u}
  {Tri : Type v} {Q : Type w} (G : Gluing Tet Tri Q) [Fintype Tet] [DecidableEq Tet]
  {act : G.Plaquette → Bool} {lab : G.Plaquette → M} {B : T.Braiding}

/-- A bundle of two points, changed, read at equal edges. -/
theorem eqToIso_trans_pairNetBundle {e e' : Tet ⊕ Tri} (he : e = e') {x y : G.Point}
    {p q : M × Bool} (hw : bundleWord (ofSystem G.dualSystem) act G.dualDir e = below [x, y])
    (hw' : bundleWord (ofSystem G.dualSystem) act G.dualDir e' = below [x, y])
    (hx : Modular.pointLabel (ofSystem G.dualSystem) lab x = p)
    (hy : Modular.pointLabel (ofSystem G.dualSystem) lab y = q) {W : T.Obj}
    (u : pointObj T p ⊗ pointObj T q ≅ W) :
    eqToIso (congrArg (G.strings T act lab) he) ≪≫ (pairNetBundle hw' hx hy ≪≫ u) =
      pairNetBundle hw hx hy ≪≫ u := by
  rw [← Iso.trans_assoc, G.pairNetBundle_cast lab he]

end

end LatticeConjectures.DualCellulation.Gluing

namespace LatticeConjectures

open DualCellulation LatticeConjectures.Modular LocalModel PreAbstractSimplicialComplex
  TriangulationB Skein.Splittings CraneYetter

noncomputable section

attribute [local instance] labelPairing labelPairingReverse

/-- At the last place the shapes lie as in the tables at both signs. -/
theorem avoidsPlace_last_tables : ∀ pos : Bool,
    (localSide 0 false false false).filter (avoidsPlace 3 pos false) =
      [⟨0, false, false, ⟨1, by decide⟩⟩, ⟨0, false, false, ⟨0, by decide⟩⟩] ∧
    (localSide 0 false false true).filter (avoidsPlace 3 pos true) =
      [⟨0, false, false, ⟨1, by decide⟩⟩, ⟨0, false, false, ⟨2, by decide⟩⟩] ∧
    (localSide 0 false true false).filter (avoidsPlace 3 pos false) = [] ∧
    ∀ s, (localSide 1 true (!s) (!s)).filter (avoidsPlace 3 pos s) = [] := by
  decide

variable {Y : Type w} [TopologicalSpace Y] {τ : TriangulationB Y}
  {G : DualCellulation.Gluing (Tet.{u} τ) (Tri τ) (Edg τ)}
  [Fintype (Tet.{u} τ)] [DecidableEq (Tet.{u} τ)] {oτ : τ.Orientation 3}
  (hG : IsGluingOf τ oτ G) {v : Fin τ.numVertices} {M : Type u} [Fintype M] [DecidableEq M]
  (T : FusionTheory M) (B : T.Braiding) {ω : Edg τ → Bool} (j : EdgeAt v → M)
  (hω : ∀ (σ : Tet.{u} τ) (s : Bool) (y : LocalPoint),
    isExit (ofSystem G.dualSystem) (G.localPoint σ s y) =
      (ω (G.plaquetteEdge (pointCurve (ofSystem G.dualSystem) (G.localPoint σ s y))) !=
        localExit s y))
  {act : G.Plaquette → Bool}
  (hact : ∀ p, act p = true ↔ (G.plaquetteEdge p).1.1 = v ∨ (G.plaquetteEdge p).1.2 = v)
  {σ : Tet.{u} τ} (hv : σ.down.1.2.2.2 = v)

omit [Fintype (Tet.{u} τ)] [DecidableEq (Tet.{u} τ)] in
/-- The points at a vertex are distinct, seen from either side. -/
theorem injective_sidePoint [Finite (Tet.{u} τ)] (s b : Bool) :
    Function.Injective ((bif b then joinPoint else id) ∘ G.localPoint σ s) := by
  have h : Function.Injective (G.localPoint σ s) := fun y y' e =>
    (Prod.ext_iff.1 (G.pointEquiv.symm.injective e)).2
  cases b
  · exact h
  · exact (Function.Involutive.injective joinPoint_joinPoint).comp h

include hG hact hv in
/-- The strings of the inner edge at the last place, seen from the two vertices, and the corners. -/
theorem exists_innerPoints_last :
    ∃ P Q : G.dualMap.SidePoint (ofSystem G.dualSystem).mid (ofSystem G.dualSystem).corner,
      bundleWord (ofSystem G.dualSystem) act G.dualDir (.inl σ) = below [P, Q] ∧
        ∀ s, joinPoint P = (bif !s then joinPoint else id)
            (G.localPoint σ s ⟨0, false, false, ⟨1, by decide⟩⟩) ∧
          joinPoint Q = (bif !s then joinPoint else id) (G.localPoint σ s
            ⟨0, false, false, bif s then ⟨2, by decide⟩ else ⟨0, by decide⟩⟩) ∧
          cornerWord (ofSystem G.dualSystem) act ((σ, s), 0) (!s) = fun _ => [] := by
  have hsel : ∀ s y, act (pointCurve (ofSystem G.dualSystem) (G.localPoint σ s y)) =
      avoidsPlace 3 (G.pos σ) s y := act_localPoint hG hact (k := 3) hv
  obtain ⟨hlo, hhi, hlo', hmid⟩ := avoidsPlace_last_tables (G.pos σ)
  refine ⟨G.localPoint σ false ⟨0, false, false, ⟨1, by decide⟩⟩,
    G.localPoint σ false ⟨0, false, false, ⟨0, by decide⟩⟩, ?_⟩
  have hR : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inl σ) =
      below [G.localPoint σ false ⟨0, false, false, ⟨1, by decide⟩⟩,
        G.localPoint σ false ⟨0, false, false, ⟨0, by decide⟩⟩] := by
    funext top
    rw [← G.edge_root σ false, G.bundleWord_root (hsel false) top]
    cases top
    · rw [hlo]
      rfl
    · rw [hlo']
      rfl
  refine ⟨hR, fun s => ?_⟩
  have hC : cornerWord (ofSystem G.dualSystem) act ((σ, s), 0) (!s) = fun _ => [] := by
    funext i
    rcases eq_or_ne i 1 with rfl | hi
    · refine (G.cornerWord_middle (hsel s)).trans ?_
      rw [hmid s]
      rfl
    · exact G.cornerWord_outer hi
  cases s
  · exact ⟨rfl, rfl, hC⟩
  · have h := G.bundleWord_root (hsel true) false
    rw [G.edge_root σ true, hR, hhi] at h
    simp only [below, cond_false, List.map_cons, List.map_nil] at h
    obtain ⟨h₁, h'⟩ := List.cons.inj h
    exact ⟨(congrArg joinPoint h₁).trans
        (joinPoint_joinPoint (G.localPoint σ true ⟨0, false, false, ⟨1, by decide⟩⟩)),
      (congrArg joinPoint (List.cons.inj h').1).trans
        (joinPoint_joinPoint (G.localPoint σ true ⟨0, false, false, ⟨2, by decide⟩⟩)), hC⟩

/-- The points of the face at a leg, seen from the side of its vertex. -/
theorem trianglePoint_eq_sidePoint (σ : Tet.{u} τ) {s : Bool} {k : Fin 3}
    {i : Fin 4} {t : Tri τ} (hk : k ≠ 0) (hi : legFace (G.pos σ) s k = i) (ht : G.face σ i = t)
    (r : Fin 3) :
    G.trianglePoint t r = (bif !s then joinPoint else id)
      (G.localPoint σ s ⟨k, false, false, bif s then r else Fin.rev r⟩) := by
  subst hi ht
  exact trianglePoint_eq_legPoint σ s hk r

/-- The chords where two strands pass into the second leg. -/
theorem localChord_fuse : ∀ pos s : Bool, (pos ^^ s) = true →
    (localChord pos ⟨0, false, false, ⟨1, by decide⟩⟩ =
        ⟨secondDart s, false, false, (bif s then 1 else Fin.rev 1 : Fin 3)⟩ ∧
      localChord pos ⟨0, false, false, bif s then ⟨2, by decide⟩ else ⟨0, by decide⟩⟩ =
        ⟨secondDart s, false, false, (bif s then 0 else Fin.rev 0 : Fin 3)⟩) ∧
    secondDart s ≠ 0 ∧ legFace pos s (secondDart s) = (statePair pos s).2 ∧
    ([⟨0, false, false, bif s then ⟨2, by decide⟩ else ⟨0, by decide⟩⟩,
      ⟨0, false, false, ⟨1, by decide⟩⟩,
      ⟨secondDart s, false, false, (bif s then 1 else Fin.rev 1 : Fin 3)⟩,
      ⟨secondDart s, false, false, (bif s then 0 else Fin.rev 0 : Fin 3)⟩] :
      List LocalPoint).Nodup := by
  decide

/-- The chords where an arc joins the legs. -/
theorem localChord_arc : ∀ pos s : Bool, (pos ^^ s) = false →
    (localChord pos ⟨0, false, false, ⟨1, by decide⟩⟩ =
        ⟨firstDart s, false, false, (bif s then 1 else Fin.rev 1 : Fin 3)⟩ ∧
      localChord pos ⟨0, false, false, bif s then ⟨2, by decide⟩ else ⟨0, by decide⟩⟩ =
        ⟨secondDart s, false, false, (bif s then 0 else Fin.rev 0 : Fin 3)⟩ ∧
      localChord pos ⟨firstDart s, false, false, (bif s then 0 else Fin.rev 0 : Fin 3)⟩ =
        ⟨secondDart s, false, false, (bif s then 1 else Fin.rev 1 : Fin 3)⟩) ∧
    (firstDart s ≠ 0 ∧ secondDart s ≠ 0 ∧ legFace pos s (firstDart s) = (statePair pos s).1 ∧
      legFace pos s (secondDart s) = (statePair pos s).2) ∧
    ([⟨0, false, false, bif s then ⟨2, by decide⟩ else ⟨0, by decide⟩⟩,
      ⟨0, false, false, ⟨1, by decide⟩⟩,
      ⟨firstDart s, false, false, (bif s then 1 else Fin.rev 1 : Fin 3)⟩,
      ⟨firstDart s, false, false, (bif s then 0 else Fin.rev 0 : Fin 3)⟩,
      ⟨secondDart s, false, false, (bif s then 1 else Fin.rev 1 : Fin 3)⟩,
      ⟨secondDart s, false, false, (bif s then 0 else Fin.rev 0 : Fin 3)⟩] :
      List LocalPoint).Nodup := by
  decide

variable {P Q : G.dualMap.SidePoint (ofSystem G.dualSystem).mid (ofSystem G.dualSystem).corner}
  {s : Bool}
  (hP : joinPoint P = (bif !s then joinPoint else id)
    (G.localPoint σ s ⟨0, false, false, ⟨1, by decide⟩⟩))
  (hQ : joinPoint Q = (bif !s then joinPoint else id)
    (G.localPoint σ s ⟨0, false, false, bif s then ⟨2, by decide⟩ else ⟨0, by decide⟩⟩))

include hP hQ in
/-- The chords of the vertex of the faces that come in. -/
theorem chords_fuse (hs : (G.pos σ ^^ s) = true)
    (h₂ : G.face σ (statePair (G.pos σ) s).2 = σ.down.face1) :
    (vertexChord (ofSystem G.dualSystem) (!s) (joinPoint P) = G.trianglePoint σ.down.face1 1 ∧
      vertexChord (ofSystem G.dualSystem) (!s) (joinPoint Q) = G.trianglePoint σ.down.face1 0) ∧
    [joinPoint Q, joinPoint P, G.trianglePoint σ.down.face1 1,
      G.trianglePoint σ.down.face1 0].Nodup := by
  obtain ⟨htab, hk, hface, hnd⟩ := localChord_fuse (G.pos σ) s hs
  rw [hP, hQ, trianglePoint_eq_sidePoint σ hk hface h₂ 1,
    trianglePoint_eq_sidePoint σ hk hface h₂ 0]
  exact ⟨⟨G.vertexChord_endPoint σ s (!s) htab.1, G.vertexChord_endPoint σ s (!s) htab.2⟩,
    (List.nodup_map_iff (injective_sidePoint s (!s))).2 hnd⟩

include hP hQ in
/-- The chords of the vertex of the faces that go out. -/
theorem chords_arc (hs : (G.pos σ ^^ s) = false)
    (h₁ : G.face σ (statePair (G.pos σ) s).1 = σ.down.face2)
    (h₂ : G.face σ (statePair (G.pos σ) s).2 = σ.down.face0) :
    (vertexChord (ofSystem G.dualSystem) (!s) (joinPoint P) = G.trianglePoint σ.down.face2 1 ∧
      vertexChord (ofSystem G.dualSystem) (!s) (joinPoint Q) = G.trianglePoint σ.down.face0 0 ∧
      vertexChord (ofSystem G.dualSystem) (!s) (G.trianglePoint σ.down.face2 0) =
        G.trianglePoint σ.down.face0 1) ∧
    [joinPoint Q, joinPoint P, G.trianglePoint σ.down.face2 1, G.trianglePoint σ.down.face2 0,
      G.trianglePoint σ.down.face0 1, G.trianglePoint σ.down.face0 0].Nodup := by
  obtain ⟨htab, ⟨hk₁, hk₂, hf₁, hf₂⟩, hnd⟩ := localChord_arc (G.pos σ) s hs
  rw [hP, hQ, trianglePoint_eq_sidePoint σ hk₁ hf₁ h₁ 1, trianglePoint_eq_sidePoint σ hk₁ hf₁ h₁ 0,
    trianglePoint_eq_sidePoint σ hk₂ hf₂ h₂ 1, trianglePoint_eq_sidePoint σ hk₂ hf₂ h₂ 0]
  exact ⟨⟨G.vertexChord_endPoint σ s (!s) htab.1, G.vertexChord_endPoint σ s (!s) htab.2.1,
    G.vertexChord_endPoint σ s (!s) htab.2.2⟩,
    (List.nodup_map_iff (injective_sidePoint s (!s))).2 hnd⟩

omit [Fintype M] [DecidableEq M] in
/-- The label of the other end of a strand. -/
theorem pointLabel_of_chord {L : M × Bool} {out : Bool}
    {x : G.dualMap.SidePoint (ofSystem G.dualSystem).mid (ofSystem G.dualSystem).corner}
    {lab : G.Plaquette → M}
    (h : Modular.pointLabel (ofSystem G.dualSystem) lab
      (vertexChord (ofSystem G.dualSystem) out (joinPoint x)) = L) :
    Modular.pointLabel (ofSystem G.dualSystem) lab x = L := by
  rw [pointLabel_vertexChord, Modular.pointLabel_joinPoint] at h
  simpa using h

include hG hact hv in
/-- **The two vertices of a tetrahedron whose last vertex is selected.** One change of the bundle
of the inner edge makes the vertex of the faces that come in the strands pushed under and the one
of the faces that go out the arc. -/
theorem exists_fourthShapes :
    ∃ e₀ : G.strings T act (flowLabels G v T ω j) (.inl σ) ≅
        simpleObj T (T.dual (j ⟨σ.down.face2.edge1, Or.inr hv⟩)) ⊗
          simpleObj T (j ⟨σ.down.face0.edge0, Or.inr hv⟩),
      IsUnitaryIso e₀ ∧
      (∀ s, (G.pos σ ^^ s) = true → ∀ (h₁ : G.face σ (statePair (G.pos σ) s).1 = σ.down.face3)
          (h₂ : G.face σ (statePair (G.pos σ) s).2 = σ.down.face1)
          (hoff : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr σ.down.face3) = below [])
          (a b : T.Obj),
        letI := B.braidedCategory
        (G.innerFamily act (flowLabels G v T ω j) B σ s).app a b ≫
            (((eqToIso (congrArg (G.strings T act (flowLabels G v T ω j)) (congrArg Sum.inr h₁)) ≪≫
                noneNetBundle T _ hoff).hom ▷ a) ⊗ₘ
              ((eqToIso (congrArg (G.strings T act (flowLabels G v T ω j)) (congrArg Sum.inr h₂)) ≪≫
                highTriangleBundle hG T j hω hact ⟨σ.down.face1, hv⟩).hom ▷ b)) =
          e₀.hom ▷ (a ⊗ b) ≫ adjointHom (fuseRight
            (simpleObj T (T.dual (j ⟨σ.down.face2.edge1, Or.inr hv⟩)) ⊗
              simpleObj T (j ⟨σ.down.face0.edge0, Or.inr hv⟩)) a b)) ∧
      ∀ s, (G.pos σ ^^ s) = false → ∀ (h₁ : G.face σ (statePair (G.pos σ) s).1 = σ.down.face2)
          (h₂ : G.face σ (statePair (G.pos σ) s).2 = σ.down.face0) (a b : T.Obj),
        letI := B.braidedCategory
        (G.innerFamily act (flowLabels G v T ω j) B σ s).app a b ≫
            (((eqToIso (congrArg (G.strings T act (flowLabels G v T ω j)) (congrArg Sum.inr h₁)) ≪≫
                highTriangleBundle hG T j hω hact ⟨σ.down.face2, hv⟩).hom ▷ a) ⊗ₘ
              ((eqToIso (congrArg (G.strings T act (flowLabels G v T ω j)) (congrArg Sum.inr h₂)) ≪≫
                highTriangleBundle hG T j hω hact ⟨σ.down.face0, hv⟩).hom ▷ b)) =
          e₀.hom ▷ (a ⊗ b) ≫ threeArc (simpleObj T (T.dual (j ⟨σ.down.face2.edge1, Or.inr hv⟩)))
            (simpleObj T (j ⟨σ.down.face0.edge0, Or.inr hv⟩)) a b
            (Y := simpleObj T (j ⟨σ.down.face2.edge0, Or.inr hv⟩))
            (Y' := simpleObj T (T.dual (j ⟨σ.down.face2.edge0, Or.inr hv⟩))) := by
  obtain ⟨P, Q, hR, hroot⟩ := exists_innerPoints_last hG hact hv
  obtain ⟨hw₁, hx₁, hz₁⟩ := trianglePoints_high hG T j hω hact σ.down.face1 hv
  obtain ⟨hw₂, hx₂, hy₂⟩ := trianglePoints_high hG T j hω hact σ.down.face2 hv
  obtain ⟨hw₀, hy₀, hz₀⟩ := trianglePoints_high hG T j hω hact σ.down.face0 hv
  -- the labels of the inner edge, from the vertex of the arc
  have hxz : Modular.pointLabel (ofSystem G.dualSystem) (flowLabels G v T ω j) P =
        opposite (edgePoint T ω j ⟨σ.down.face2.edge1, Or.inr hv⟩) ∧
      Modular.pointLabel (ofSystem G.dualSystem) (flowLabels G v T ω j) Q =
        edgePoint T ω j ⟨σ.down.face0.edge0, Or.inr hv⟩ := by
    have h := chords_arc (hroot (G.pos σ)).1 (hroot (G.pos σ)).2.1 (bne_self_eq_false _)
      (by rw [hG.1 σ]; cases G.pos σ <;> rfl)
      (by rw [hG.1 σ]; cases G.pos σ <;> rfl)
    exact ⟨pointLabel_of_chord ((congrArg _ h.1.1).trans hx₂),
      pointLabel_of_chord ((congrArg _ h.1.2.1).trans hz₀)⟩
  refine ⟨pairNetBundle hR hxz.1 hxz.2 ≪≫ (loopBackIso T _ _ ⊗ᵢ loopIso T _ _), ?_, ?_, ?_⟩
  · exact IsUnitaryIso.trans (isUnitaryIso_pairNetBundle hR hxz.1 hxz.2)
      (isUnitaryIso_tensorIso (adjointHom_loopBackIso _ _) (adjointHom_loopIso _ _))
  · intro s hs h₁ h₂ hoff a b
    obtain ⟨hc, hnd⟩ := chords_fuse (hroot s).1 (hroot s).2.1 hs h₂
    have e₁ : bundleWord (ofSystem G.dualSystem) act G.dualDir
        (G.dualMap.edge (G.dualMap.firstLeg G.dualDir ((σ, s), 0))) = below [] := by
      rw [(G.edge_legs σ s).1, h₁, hoff]
    have e₂ := (congrArg (bundleWord (ofSystem G.dualSystem) act G.dualDir)
      ((G.edge_legs σ s).2.trans (congrArg Sum.inr h₂))).trans hw₁
    have e₀ := (congrArg (bundleWord (ofSystem G.dualSystem) act G.dualDir)
      (G.edge_root σ s)).trans hR
    refine Gluing.restrict_app_eq
      (netFamily_fuseRight_loop B e₀ e₁ e₂ (hroot s).2.2 hxz.1 hxz.2 hc.1 hc.2 hx₁ hz₁ hnd a b)
      ?_ ?_ ?_
    · exact G.eqToIso_trans_pairNetBundle (G.edge_root σ s).symm hR e₀ _ _ _
    · exact (G.noneNetBundle_cast (G.edge_legs σ s).1.symm e₁).trans
        (G.noneNetBundle_cast (congrArg Sum.inr h₁) hoff).symm
    · exact (G.eqToIso_trans_pairNetBundle (G.edge_legs σ s).2.symm
        ((congrArg _ (congrArg Sum.inr h₂)).trans hw₁) e₂ _ _ _).trans
          (G.eqToIso_trans_pairNetBundle (congrArg Sum.inr h₂) _ hw₁ _ _ _).symm
  · intro s hs h₁ h₂ a b
    obtain ⟨hc, hnd⟩ := chords_arc (hroot s).1 (hroot s).2.1 hs h₁ h₂
    have e₁ := (congrArg (bundleWord (ofSystem G.dualSystem) act G.dualDir)
      ((G.edge_legs σ s).1.trans (congrArg Sum.inr h₁))).trans hw₂
    have e₂ := (congrArg (bundleWord (ofSystem G.dualSystem) act G.dualDir)
      ((G.edge_legs σ s).2.trans (congrArg Sum.inr h₂))).trans hw₀
    have e₀ := (congrArg (bundleWord (ofSystem G.dualSystem) act G.dualDir)
      (G.edge_root σ s)).trans hR
    refine Gluing.restrict_app_eq
      (netFamily_threeArc_loop B e₀ e₁ e₂ (hroot s).2.2 hxz.1 hxz.2 hy₂ hc.1 hc.2.1 hc.2.2 hx₂
        hy₀ hz₀ hnd a b)
      ?_ ?_ ?_
    · exact G.eqToIso_trans_pairNetBundle (G.edge_root σ s).symm hR e₀ _ _ _
    · exact (G.eqToIso_trans_pairNetBundle (G.edge_legs σ s).1.symm
        ((congrArg _ (congrArg Sum.inr h₁)).trans hw₂) e₁ _ _ _).trans
          (G.eqToIso_trans_pairNetBundle (congrArg Sum.inr h₁) _ hw₂ _ _ _).symm
    · exact (G.eqToIso_trans_pairNetBundle (G.edge_legs σ s).2.symm
        ((congrArg _ (congrArg Sum.inr h₂)).trans hw₀) e₂ _ _ _).trans
          (G.eqToIso_trans_pairNetBundle (congrArg Sum.inr h₂) _ hw₀ _ _ _).symm

/-- The trace of the two shapes, where the face without strings carries one label. -/
theorem qtrace_lastChain {lab : G.Plaquette → M}
    {x y z a₃ b₃ a₁ a₂ a₀ c₁ c₂ c₀ : M} (h : b₃ = a₃) {t : Tet.{u} τ ⊕ Tri τ}
    (hoff : bundleWord (ofSystem G.dualSystem) act G.dualDir t = below [])
    (x₃ : (G.strings T act lab t ⊗ simpleObj T a₃).carrier b₃)
    {u : splitIndex T a₃ a₁ a₂ a₀}
    (f₁ : simpleObj T c₁ ⟶ (simpleObj T (T.dual x) ⊗ simpleObj T z) ⊗ simpleObj T a₁)
    (g₂ : (simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a₂ ⟶ simpleObj T c₂)
    (g₀ : (simpleObj T (T.dual y) ⊗ simpleObj T z) ⊗ simpleObj T a₀ ⟶ simpleObj T c₀)
    (u' : splitIndex T b₃ c₁ c₂ c₀) :
    letI := B.braidedCategory
    qtrace (((component x₃ ≫ (noneNetBundle T lab hoff).hom ▷ _) ⊗ₘ f₁) ≫
        adjointHom (adjointHom (fuseRight (simpleObj T (T.dual x) ⊗ simpleObj T z) _ _)) ≫
        _ ◁ theoryCoupon u ≫ threeArc (Y := simpleObj T y) (Y' := simpleObj T (T.dual y))
          (simpleObj T (T.dual x)) (simpleObj T z) _ _ ≫ (g₂ ⊗ₘ g₀) ≫ theoryCouponDual u') =
      modelTrace₃ B x y z (theoryCoupon u) f₁ g₂ g₀
        (theoryCouponDual (castIndex (ι := splitIndex T) h rfl rfl rfl u')) := by
  subst h
  rw [component_whiskerRight_noneNetBundle, adjointHom_adjointHom]
  rfl

/-- **The factor of a tetrahedron whose last vertex is selected** is the local model of that
place at the junctions carried to the labels of the loops, conjugated at a negative tetrahedron. -/
theorem tetEntry_fourthPlace (γ β : CraneYetter.State τ (splitIndex T))
    (h₃ : β.1 σ.down.face3 = γ.1 σ.down.face3)
    (J : ∀ t, Junction T (G.strings T act (flowLabels G v T ω j) (.inr t)))
    {x₃ : (G.strings T act (flowLabels G v T ω j) (.inr σ.down.face3) ⊗
      simpleObj T (γ.1 σ.down.face3)).carrier (β.1 σ.down.face3)}
    {x₁ : (G.strings T act (flowLabels G v T ω j) (.inr σ.down.face1) ⊗
      simpleObj T (γ.1 σ.down.face1)).carrier (β.1 σ.down.face1)}
    {x₂ : (G.strings T act (flowLabels G v T ω j) (.inr σ.down.face2) ⊗
      simpleObj T (γ.1 σ.down.face2)).carrier (β.1 σ.down.face2)}
    {x₀ : (G.strings T act (flowLabels G v T ω j) (.inr σ.down.face0) ⊗
      simpleObj T (γ.1 σ.down.face0)).carrier (β.1 σ.down.face0)}
    (hJ₃ : J σ.down.face3 = ⟨_, _, x₃⟩) (hJ₁ : J σ.down.face1 = ⟨_, _, x₁⟩)
    (hJ₂ : J σ.down.face2 = ⟨_, _, x₂⟩) (hJ₀ : J σ.down.face0 = ⟨_, _, x₀⟩) :
    G.tetEntry (netKernels (ofSystem G.dualSystem) act (flowLabels G v T ω j) B G.dualBranching)
        (stateCoupons T G hG.1 γ) (stateCoupons T G hG.1 β) σ J =
      orientedValue oτ β σ.down (modelTrace₃ B (j ⟨σ.down.face2.edge1, Or.inr hv⟩)
        (j ⟨σ.down.face2.edge0, Or.inr hv⟩) (j ⟨σ.down.face0.edge0, Or.inr hv⟩)
        (theoryCoupon (γ.2 σ.down))
        (component x₁ ≫ (highTriangleBundle hG T j hω hact ⟨σ.down.face1, hv⟩).hom ▷ _)
        ((highTriangleBundle hG T j hω hact ⟨σ.down.face2, hv⟩).inv ▷ _ ≫ coordinate x₂)
        ((highTriangleBundle hG T j hω hact ⟨σ.down.face0, hv⟩).inv ▷ _ ≫ coordinate x₀)
        (theoryCouponDual (castIndex (ι := splitIndex T) h₃ rfl rfl rfl (β.2 σ.down)))) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hoff := bundleWord_triangle_off hG hact (t := σ.down.face3)
    ((σ.down.2.1.trans (σ.down.2.2.1.trans σ.down.2.2.2.1)).trans_eq hv).ne
    ((σ.down.2.2.1.trans σ.down.2.2.2.1).trans_eq hv).ne (σ.down.2.2.2.1.trans_eq hv).ne
  obtain ⟨e₀, he₀, hfuse, harc⟩ := exists_fourthShapes hG T B j hω hact hv
  let P : Fin 4 → T.Obj :=
    ![simpleObj T (T.dual (j ⟨σ.down.face2.edge0, Or.inr hv⟩)) ⊗
        simpleObj T (j ⟨σ.down.face0.edge0, Or.inr hv⟩),
      simpleObj T (T.dual (j ⟨σ.down.face2.edge1, Or.inr hv⟩)) ⊗
        simpleObj T (j ⟨σ.down.face0.edge0, Or.inr hv⟩),
      simpleObj T (T.dual (j ⟨σ.down.face2.edge1, Or.inr hv⟩)) ⊗
        simpleObj T (j ⟨σ.down.face2.edge0, Or.inr hv⟩), 𝟙_ T.Obj]
  let e : ∀ i, G.strings T act (flowLabels G v T ω j)
      (.inr (![σ.down.face0, σ.down.face1, σ.down.face2, σ.down.face3] i)) ≅ P i
    | 0 => highTriangleBundle hG T j hω hact ⟨σ.down.face0, hv⟩
    | 1 => highTriangleBundle hG T j hω hact ⟨σ.down.face1, hv⟩
    | 2 => highTriangleBundle hG T j hω hact ⟨σ.down.face2, hv⟩
    | 3 => noneNetBundle T _ hoff
  have he : ∀ i, IsUnitaryIso (e i)
    | 0 | 1 | 2 => (isUnitaryIso_triangleBundles hG T hω hact).2.2 _
    | 3 => isUnitaryIso_noneNetBundle hoff
  let N : ∀ b, (simpleObj T (T.dual (j ⟨σ.down.face2.edge1, Or.inr hv⟩)) ⊗
        simpleObj T (j ⟨σ.down.face0.edge0, Or.inr hv⟩)) ⊗
      (simpleObj T (γ.1 (![σ.down.face0, σ.down.face1, σ.down.face2, σ.down.face3]
        (Gluing.sidePair b).1)) ⊗ simpleObj T (γ.1 (![σ.down.face0, σ.down.face1, σ.down.face2,
          σ.down.face3] (Gluing.sidePair b).2))) ⟶
      (P (Gluing.sidePair b).1 ⊗ simpleObj T (γ.1 (![σ.down.face0, σ.down.face1, σ.down.face2,
          σ.down.face3] (Gluing.sidePair b).1))) ⊗
        (P (Gluing.sidePair b).2 ⊗ simpleObj T (γ.1 (![σ.down.face0, σ.down.face1, σ.down.face2,
          σ.down.face3] (Gluing.sidePair b).2))) := fun b => match b with
    | true => adjointHom (fuseRight
        (simpleObj T (T.dual (j ⟨σ.down.face2.edge1, Or.inr hv⟩)) ⊗
          simpleObj T (j ⟨σ.down.face0.edge0, Or.inr hv⟩)) _ _)
    | false => threeArc (Y := simpleObj T (j ⟨σ.down.face2.edge0, Or.inr hv⟩))
        (Y' := simpleObj T (T.dual (j ⟨σ.down.face2.edge0, Or.inr hv⟩)))
        (simpleObj T (T.dual (j ⟨σ.down.face2.edge1, Or.inr hv⟩)))
        (simpleObj T (j ⟨σ.down.face0.edge0, Or.inr hv⟩)) _ _
  refine (tetEntry_eq_orientedValue hG.1 _ γ β σ (hG.pos_eq_true_iff σ)
    (G.innerFamily act (flowLabels G v T ω j) B σ)
    (fun s => G.vertexKernel_netKernels (flowLabels G v T ω j) B σ s) he₀ he
    N
    (fun s => ?_) J x₃ x₁ x₂ x₀ hJ₃ hJ₁ hJ₂ hJ₀).trans ?_
  · refine (fun key => key _ rfl (congrFun (hG.1 σ) _) (congrFun (hG.1 σ) _))
      (?_ : ∀ b, (G.pos σ ^^ s) = b →
        ∀ (h₁ : G.face σ (statePair (G.pos σ) s).1 =
            ![σ.down.face0, σ.down.face1, σ.down.face2, σ.down.face3] (Gluing.sidePair b).1)
          (h₂ : G.face σ (statePair (G.pos σ) s).2 =
            ![σ.down.face0, σ.down.face1, σ.down.face2, σ.down.face3] (Gluing.sidePair b).2),
        (G.innerFamily act (flowLabels G v T ω j) B σ s).app
            (simpleObj T (γ.1 (![σ.down.face0, σ.down.face1, σ.down.face2, σ.down.face3]
              (Gluing.sidePair b).1)))
            (simpleObj T (γ.1 (![σ.down.face0, σ.down.face1, σ.down.face2, σ.down.face3]
              (Gluing.sidePair b).2))) ≫
          (((eqToIso (congrArg (fun t => G.strings T act (flowLabels G v T ω j) (.inr t)) h₁) ≪≫
              e (Gluing.sidePair b).1).hom ▷ _) ⊗ₘ
            ((eqToIso (congrArg (fun t => G.strings T act (flowLabels G v T ω j) (.inr t)) h₂) ≪≫
              e (Gluing.sidePair b).2).hom ▷ _)) = e₀.hom ▷ _ ≫ N b)
    rintro (_ | _) hp h₁ h₂
    · exact harc s hp h₁ h₂ _ _
    · exact hfuse s hp h₁ h₂ hoff _ _
  · congr 1
    exact qtrace_lastChain T B h₃ hoff x₃ _ _ _ (β.2 σ.down)

variable [DecidableEq G.Plaquette]

/-- **The last place between two states that agree off the vertex**, with the completed
junctions. -/
theorem DualCellulation.stageTetEntry_fourthPlace {γ β : CraneYetter.State τ (splitIndex T)}
    (h : AgreeOff v γ β)
    (x : ∀ t : {t // TriangleHasVertex v t},
      (G.strings T (vertexCurves G v) (flowLabels G v T ω j) (.inr t.1) ⊗
        simpleObj T (γ.1 t.1)).carrier (β.1 t.1))
    (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.2.2 = v}) :
    stageTetEntry T B hG γ β ω j ⟨⟨σ.1⟩, Or.inr (Or.inr (Or.inr σ.2))⟩
        (fun t => ⟨_, _, x t⟩) =
      orientedValue oτ β σ.1 (modelTrace₃ B (j ⟨σ.1.face2.edge1, Or.inr σ.2⟩)
        (j ⟨σ.1.face2.edge0, Or.inr σ.2⟩) (j ⟨σ.1.face0.edge0, Or.inr σ.2⟩)
        (theoryCoupon (γ.2 σ.1))
        (component (x ⟨σ.1.face1, Or.inr (Or.inr σ.2)⟩) ≫
          (highTriangleBundle hG T j hω vertexCurves_eq_true_iff ⟨σ.1.face1, σ.2⟩).hom ▷ _)
        ((highTriangleBundle hG T j hω vertexCurves_eq_true_iff ⟨σ.1.face2, σ.2⟩).inv ▷ _ ≫
          coordinate (x ⟨σ.1.face2, Or.inr (Or.inr σ.2)⟩))
        ((highTriangleBundle hG T j hω vertexCurves_eq_true_iff ⟨σ.1.face0, σ.2⟩).inv ▷ _ ≫
          coordinate (x ⟨σ.1.face0, Or.inr (Or.inr σ.2)⟩))
        (theoryCouponDual (castIndex (ι := splitIndex T)
          (h.label σ.1.face3 ((σ.1.2.1.trans (σ.1.2.2.1.trans σ.1.2.2.2.1)).trans_eq σ.2).ne
            ((σ.1.2.2.1.trans σ.1.2.2.2.1).trans_eq σ.2).ne
            (σ.1.2.2.2.1.trans_eq σ.2).ne).symm rfl rfl rfl (β.2 σ.1)))) := by
  have h₁ := ((σ.1.2.1.trans (σ.1.2.2.1.trans σ.1.2.2.2.1)).trans_eq σ.2).ne
  have h₂ := ((σ.1.2.2.1.trans σ.1.2.2.2.1).trans_eq σ.2).ne
  have h₃ := (σ.1.2.2.2.1.trans_eq σ.2).ne
  let J₀ : ∀ t : {t // TriangleHasVertex v t},
      Junction T (G.strings T (vertexCurves G v) (flowLabels G v T ω j) (.inr t.1)) :=
    fun t => ⟨_, _, x t⟩
  obtain ⟨x₃, hx₃⟩ := exists_completeJunctions_eq hG vertexCurves_eq_true_iff
    (flowLabels G v T ω j) J₀ (t := σ.1.face3) (not_or.2 ⟨h₁, not_or.2 ⟨h₂, h₃⟩⟩)
    (h.label σ.1.face3 h₁ h₂ h₃)
  exact tetEntry_fourthPlace hG T B j hω vertexCurves_eq_true_iff (σ := ⟨σ.1⟩) σ.2 γ β _ _
    hx₃ (completeJunctions_of_hasVertex hG vertexCurves_eq_true_iff _ γ.1 J₀
      ⟨σ.1.face1, Or.inr (Or.inr σ.2)⟩)
    (completeJunctions_of_hasVertex hG vertexCurves_eq_true_iff _ γ.1 J₀
      ⟨σ.1.face2, Or.inr (Or.inr σ.2)⟩)
    (completeJunctions_of_hasVertex hG vertexCurves_eq_true_iff _ γ.1 J₀
      ⟨σ.1.face0, Or.inr (Or.inr σ.2)⟩)

end

end LatticeConjectures
