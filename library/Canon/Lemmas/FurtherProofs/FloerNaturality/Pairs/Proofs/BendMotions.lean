/-
Bend morphisms commute with sewn diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.ImageVertices
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.TurnedBends
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.TurnedVertices
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.VertexBends

/-!
# Bends and diffeomorphisms

A diffeomorphism of a surface that is a rotation by a sign in the coordinate of a disc is sewn to a
turn of the torus.  Bend morphisms commute with the isomorphisms of the two diffeomorphisms.

## Main results

* `FurtherProofs.FloerNaturality.IsBendHom.comp_moveIso`: a vertex and its image.
* `FurtherProofs.FloerNaturality.IsBend.comp_moveIso`: all vertices.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality
open FloerTheory.AbsoluteGrading (mem_newMap_source)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open FloerAnalysis.SymFamily (symmetricHomeomorph)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Two composites of morphisms with the same source and target. -/
private theorem assoc_square {C : Type*} [Category C] {A A' B B' D D' : C} {a : A ⟶ B} {v : B ⟶ D}
    {m : D ⟶ D'} {n : B ⟶ B'} {w : B' ⟶ D'} {x : A ⟶ A'} {a' : A' ⟶ B'} (h : v ≫ m = n ≫ w)
    (h' : a ≫ n = x ≫ a') : (a ≫ v) ≫ m = x ≫ a' ≫ w := by
  rw [Category.assoc, h, reassoc_of% h']

/-- A square, after an isomorphism. -/
private theorem comp_of_comp {C : Type*} [Category C] {A A' B B' D D' : C} {i : A ⟶ B} {j : B ⟶ A}
    {g : A ⟶ D} {n : D ⟶ D'} {x : B ⟶ B'} {y : B' ⟶ A'} {g' : A' ⟶ D'} (hij : i ≫ j = 𝟙 _)
    (h : (j ≫ g) ≫ n = x ≫ y ≫ g') : g ≫ n = (i ≫ x ≫ y) ≫ g' := by
  rw [Category.assoc, Category.assoc, ← h, Category.assoc, reassoc_of% hij]

variable {E : PointedDiagram} {X : SurfaceMotion E} {N : NeckPlace E}
  {c : BoundaryCoordinates E.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)}
  {X' : SurfaceMotion (N.model hc)} {σ : ℂ} {T : AngleTorus → AngleTorus} (hT : IsTorusTurn T σ)
  (hX : ∀ x ∈ (N.coord.coord 0).source, X.map x ∈ (N.coord.coord 0).source ∧
    N.coord.coord 0 (X.map x) = σ * N.coord.coord 0 x)
  (hXo : ∀ x ∈ (oldMap c).source, X'.map (oldMap c x) = oldMap c (X.map x))
  (hXn : ∀ y ∈ (newMap c).source, X'.map (newMap c y) = newMap c (T y))

include hXo hXn in
/-- The images of circles off the disc with one more on the torus. -/
theorem SurfaceMotion.family_addCircle {a : CircleFamily E} (ha : N.Misses a)
    {δ : Circle → AngleTorus} (hδ : ∀ t, δ t ∉ (torusCoordinates.coord 0).source) :
    X'.family (N.addCircle hc a δ) = N.addCircle hc (X.family a) (T ∘ δ) := by
  have h₀ : ∀ a δ, N.addCircle hc a δ (Fin.last _) = newMap c ∘ δ := fun _ δ =>
    Fin.snoc_last (α := fun _ => Circle → ModelSurface c) _ _
  have h₁ : ∀ a δ i, N.addCircle hc a δ (Fin.castSucc i) = oldMap c ∘ a i := fun a δ i =>
    Fin.snoc_castSucc (α := fun _ => Circle → ModelSurface c) _ _ i
  refine funext (Fin.lastCases ?_ fun i => ?_)
  · simp only [SurfaceMotion.family, h₀]
    exact funext fun t => hXn _ (mem_newMap_source hc.target (hδ t))
  · simp only [SurfaceMotion.family, h₁]
    exact funext fun t => hXo _ (hc.mem_oldMap_source fun h => ha i t h.1)

include hT hXo hXn in
/-- The images of circles off the disc with a coordinate circle of the torus, as sets. -/
theorem SurfaceMotion.range_family_addCircle {a : CircleFamily E} (ha : N.Misses a)
    {δ : Circle → AngleTorus} (hδ : δ = torusLower ∨ δ = torusUpper) :
    (range fun i => range (X'.map ∘ N.addCircle hc a δ i)) =
      range (range ∘ N.addCircle hc (X.family a) δ) := by
  refine congrArg range (funext fun i => (congrArg range (congrFun
    (SurfaceMotion.family_addCircle hXo hXn ha fun t => ?_) i)).trans
      (N.range_addCircle hc _ (hT.range_comp hδ) i))
  rcases hδ with rfl | rfl
  exacts [(mk_notMem_torusCoord_source t).1, (mk_notMem_torusCoord_source t).2]

include hXo hXn in
/-- The images of the tuples with one more point on the torus. -/
theorem SurfaceMotion.map_gluePoint {d : ℕ} {q : Fin d → E.Surface}
    (hq : ∀ i, q i ∉ (N.coord.coord 0).source) {p : AngleTorus}
    (hp : p ∉ (torusCoordinates.coord 0).source) :
    symmetricHomeomorph X'.map (gluePoint (oldMap c) (SymmetricProductSpace.mk q, newMap c p)) =
      gluePoint (oldMap c)
        (symmetricHomeomorph X.map (SymmetricProductSpace.mk q), newMap c (T p)) := by
  refine ((congrArg (symmetricHomeomorph X'.map) (gluePoint_mk q _)).trans
    (SymFamily.symmetricMap_mk X'.map _)).trans (Eq.trans (congrArg SymmetricProductSpace.mk
      (funext fun i => i.cases ?_ fun j => ?_)) ((congrArg (fun x => gluePoint (oldMap c)
        (x, newMap c (T p))) (SymFamily.symmetricMap_mk X.map q)).trans (gluePoint_mk _ _)).symm)
  · exact hXn _ (mem_newMap_source hc.target hp)
  · exact hXo _ (hc.mem_oldMap_source fun h => hq j h.1)

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k} {f : Flavour} {S S₁ : TupleSystem E}
  {Q Q₁ : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ a₁ b₁ : CircleFamily E}

variable (hC : X.Carries m S Q a₀ b₀ S₁ Q₁ a₁ b₁) {S' S₁' : TupleSystem (N.model hc)}
  {Q' Q₁' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' a₁' b₁' : CircleFamily (N.model hc)}
  {hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀'} {hB₁ : N.Bends hc m S₁ Q₁ a₁ b₁ S₁' Q₁' a₁' b₁'}
  {hQ' : IsSidedClass (E := N.model hc) m S' Q'}
  {hR' : HasReferences (E := N.model hc) m Q' a₀' b₀'}
  {hQ₁' : IsSidedClass (E := N.model hc) m S₁' Q₁'}
  {hR₁' : HasReferences (E := N.model hc) m Q₁' a₁' b₁'}
  (hC' : X'.Carries m S' Q' a₀' b₀' S₁' Q₁' a₁' b₁') (hS₁' : DependsOnCircles S₁')

/-- Two morphisms that are maps of the generators, followed by the identifications, agree when the
maps do. -/
private theorem comp_moveIso_of_eq {u : CircleVertex m f S Q a₀ b₀} (M : MovedPath X S₁ u)
    {v' t : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'}
    {v₁' t₁ : CircleVertex (E := N.model hc) m f S₁' Q₁' a₁' b₁'}
    {r : {x : (withCircles u.isLower u.isUpper u.crosses).Generator | x.1 ∈ S u.lower u.upper} ≃
      {x : (withCircles t.isLower t.isUpper t.crosses).Generator | x.1 ∈ S' t.lower t.upper}}
    {r₁ : {x : (withCircles (X.isDiagramFamily u.isLower) (X.isDiagramFamily u.isUpper)
      (X.crosses u.isLower u.isUpper u.crosses)).Generator |
        x.1 ∈ S₁ (X.family u.lower) (X.family u.upper)} ≃
      {x : (withCircles t₁.isLower t₁.isUpper t₁.crosses).Generator | x.1 ∈ S₁' t₁.lower t₁.upper}}
    {e : {x : (withCircles t.isLower t.isUpper t.crosses).Generator | x.1 ∈ S' t.lower t.upper} ≃
      {x : (withCircles t₁.isLower t₁.isUpper t₁.crosses).Generator | x.1 ∈ S₁' t₁.lower t₁.upper}}
    {k k₁ k'} (h : (moveIso hC' hQ' hR' hQ₁' hR₁' t t₁).hom = VariableComplex.homMk (C := t.complex)
      (C' := t₁.complex) (relabel (ZMod 2) f.levels e) k')
    (he : r.trans e = (hC.equiv u).trans r₁) :
    (VariableComplex.homMk (C := M.source.complex) (C' := t.complex) (relabel (ZMod 2) f.levels r)
      k ≫ (vertexIso hQ' hR' t v').hom) ≫ (moveIso hC' hQ' hR' hQ₁' hR₁' v' v₁').hom =
        M.hom hC ≫ VariableComplex.homMk (C := (M.target hC).complex) (C' := t₁.complex)
          (relabel (ZMod 2) f.levels r₁) k₁ ≫ (vertexIso hQ₁' hR₁' t₁ v₁').hom := by
  have e₁ : (vertexIso hQ' hR' t v').hom ≫ (moveIso hC' hQ' hR' hQ₁' hR₁' v' v₁').hom =
      (moveIso hC' hQ' hR' hQ₁' hR₁' t v₁').hom :=
    congrArg Iso.hom (vertexIso_moveIso hC' hQ' hR' hQ₁' hR₁' t v' v₁')
  have e₂ : (moveIso hC' hQ' hR' hQ₁' hR₁' t t₁).hom ≫ (vertexIso hQ₁' hR₁' t₁ v₁').hom =
      (moveIso hC' hQ' hR' hQ₁' hR₁' t v₁').hom :=
    congrArg Iso.hom (moveIso_vertexIso hC' hQ' hR' hQ₁' hR₁' t t₁ v₁')
  refine assoc_square (e₁.trans e₂.symm) ?_
  rw [h]
  refine (VariableComplex.homMk_comp k k').trans
    (Eq.trans ?_ (VariableComplex.homMk_comp _ k₁).symm)
  have e₃ : relabel (ZMod 2) f.levels e ∘ₗ relabel (ZMod 2) f.levels r =
      relabel (ZMod 2) f.levels r₁ ∘ₗ relabel (ZMod 2) f.levels (hC.equiv u) := by
    rw [← relabel_trans, ← relabel_trans, he]
  congr 1

include hT hXo hXn in
/-- The images of the generators with one more point on the torus. -/
private theorem map_equiv {u : CircleVertex m f S Q a₀ b₀} (M : MovedPath X S₁ u) (hu : M.source.IsGood N)
    (hu₁ : (M.target hC).IsGood N)
    (x : {x : (withCircles u.isLower u.isUpper u.crosses).Generator | x.1 ∈ S u.lower u.upper}) :
    (hu₁.equiv hB₁ (hC.equiv u x)).1.1 = symmetricHomeomorph X'.map (hu.equiv hB x).1.1 := by
  obtain ⟨q, hq, hqx⟩ := x.1.2.1
  have h1 := SurfaceMotion.map_gluePoint hXo hXn (q := q) (fun i h => by
    obtain ⟨t, ht⟩ : ∃ t, u.lower i t = q i := hq i
    exact hu.lower i t (ht.symm ▸ h)) (mk_notMem_torusCoord_source 1).1
  have h2 : T (AngleTorus.mk 1 1) = AngleTorus.mk 1 1 := by
    rcases hT with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [rfl, OneHandle.halfTurn_crossings.1]
  rw [hqx, h2] at h1
  exact h1.symm

include hT hX hXo hXn hS₁' in
/-- **Bend morphisms of a vertex and of its image.** -/
theorem IsBendHom.comp_moveIso {u : CircleVertex m f S Q a₀ b₀} (M : MovedPath X S₁ u)
    (hu : M.source.IsGood N) (hu₁ : (M.target hC).IsGood N)
    (hV : (markedData (D := withCircles u.isLower u.isUpper u.crosses) (X.marked M.surface)
      M.path.1).nearDiagonal = (markedData (D := withCircles (X.isDiagramFamily u.isLower)
        (X.isDiagramFamily u.isUpper) (X.crosses u.isLower u.isUpper u.crosses)) M.surface
          M.image.1).nearDiagonal)
    (hg : (markedData (D := withCircles u.isLower u.isUpper u.crosses) (X.marked M.surface)
      M.path.1).metric = (markedData (D := withCircles (X.isDiagramFamily u.isLower)
        (X.isDiagramFamily u.isUpper) (X.crosses u.isLower u.isUpper u.crosses)) M.surface
          M.image.1).metric)
    {v' : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'}
    {v₁' : CircleVertex (E := N.model hc) m f S₁' Q₁' a₁' b₁'} {φ φ₁}
    (hφ : IsBendHom hB hQ' hR' hu v' φ) (hφ₁ : IsBendHom hB₁ hQ₁' hR₁' hu₁ v₁' φ₁) :
    φ ≫ (moveIso hC' hQ' hR' hQ₁' hR₁' v' v₁').hom = M.hom hC ≫ φ₁ := by
  have hφ' : IsBendOver hB hQ' hR' hu (X.marked M.surface) M.image.2.1 v' φ := M.path_eq ▸ hφ
  have hP₀ := isTorusStructure_pulledStructure (φ := .refl 𝓘(ℝ, ℂ) AngleTorus ∞) fun _ _ => rfl
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  obtain ⟨U, hU, C, hne⟩ := exists_isNeckOver (N := hu₁.place) (hc := hc) hu₁.isQuiet hu₁.isQuiet
    hu₁.isKeptBy M.image.2.2.1 M.image.2.2.1 hP₀
  obtain ⟨δ₁, hδ₁, h₁⟩ := hφ₁ U hU C 1 h1 _ hP₀
  obtain ⟨δ, hδ, h⟩ := hφ' _ (hT.preimage_mem_nhds hc.target hU) C 1 h1 _ (hP₀.turned hT)
  obtain ⟨b, hb, hbm⟩ := exists_between (lt_min (lt_min hδ₁ hδ) (by norm_num : (0 : ℝ) < 1 / 64))
  obtain ⟨hbm, hb'⟩ := lt_min_iff.1 hbm
  obtain ⟨hbδ₁, hbδ⟩ := lt_min_iff.1 hbm
  obtain ⟨W, R, hN, A₁, hA₁⟩ := hne b ⟨hb, hb'.le⟩
  have hN := (hN b ⟨le_rfl, hb'.le⟩).1
  obtain ⟨O₁, hO₁, h₁⟩ := h₁ b ⟨hb, hbδ₁⟩ W R hN A₁ hA₁
  have hl := SurfaceMotion.range_family_addCircle hT hXo hXn hu.lower (.inl rfl)
  have hup := SurfaceMotion.range_family_addCircle hT hXo hXn hu.upper (.inr rfl)
  let e : hu.gens S' ≃ hu₁.gens S₁' :=
    (hu.equiv hB).symm.trans ((hC.equiv u).trans (hu₁.equiv hB₁))
  have key (x) : (e x).1.1 = symmetricHomeomorph X'.map x.1.1 := by
    obtain ⟨x, rfl⟩ := (hu.equiv hB).surjective x
    exact (congrArg (fun y => (hu₁.equiv hB₁ (hC.equiv u y)).1.1)
      ((hu.equiv hB).symm_apply_apply x)).trans (map_equiv hT hXo hXn hC M hu hu₁ x)
  obtain ⟨A', hA', -⟩ := exists_data_through (P := hu.place.model hc) (Q := hu₁.place.model hc)
    X'.isOrientationPreservingOn rfl hl hup (fun k => ⟨k, (congrFun X'.comp_w k).symm⟩) A₁
  obtain ⟨O, hO, h⟩ := h b ⟨hb, hbδ⟩ (X'.marked W) R (hN.turned hT hX hXo hXn hV hg) A'
    (hA' W R hA₁)
  obtain ⟨q₁, hq₁, hq⟩ := exists_lowPath_mem (D := hu₁.place.model hc) (hu₁.gens S₁') hA₁
    (inter_mem hO₁ hO)
  let q : LowPath A' 3 (hu.gens S') (X'.marked W) :=
    ⟨q₁.1, hA' W q₁.1 q₁.2.1, isLowRegular_through (P := hu.place.model hc)
      (Q := hu₁.place.model hc) X'.isOrientationPreservingOn rfl hl hup (fun x hx =>
        ⟨_, (e ⟨x, hx⟩).2, by
          obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x.1
          exact ⟨p, .refl _, hp, ((key ⟨x, hx⟩).trans (hp ▸ SymFamily.symmetricMap_mk _ p)).symm⟩⟩)
      q₁.2.2⟩
  obtain ⟨k₁, rfl⟩ := h₁ q₁ hq₁
  obtain ⟨k, rfl⟩ := h q hq
  let t := hu.bend hB ⟨A', q⟩
  let t₁ := hu₁.bend hB₁ ⟨A₁, q₁⟩
  obtain ⟨k', hk'⟩ : ∃ k', (moveIso hC' hQ' hR' hQ₁' hR₁' t t₁).hom = VariableComplex.homMk
      (C := t.complex) (C' := t₁.complex) (relabel (ZMod 2) f.levels e) k' :=
    moveIso_eq_homMk hC' hQ' hR' hQ₁' hR₁' hS₁' (v := t) (w := t₁) (q := ⟨A', q⟩) rfl hl hup key
  have he : (hu.equiv hB).trans e = (hC.equiv u).trans (hu₁.equiv hB₁) := by
    rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]
  exact comp_moveIso_of_eq hC hC' M (t := t) (t₁ := t₁) (r := hu.equiv hB) (r₁ := hu₁.equiv hB₁)
    (e := e) (k := k) (k₁ := k₁) hk' he

include hT hXo hXn hS₁' in
/-- **Bends and diffeomorphisms**: bends of vertices commute with the isomorphisms of two sewn
diffeomorphisms. -/
theorem IsBend.comp_moveIso {L L₀ : NeckPlace E} {l : ℝ}
    (hX : ∀ x ∈ (L.coord.coord 0).source, X.map x ∈ (L.coord.coord 0).source ∧
      L.coord.coord 0 (X.map x) = σ * L.coord.coord 0 x)
    (hL : IsShrunkCoordinate L.coord L₀.coord (1 / 2)) (hN : IsShrunkCoordinate N.coord L.coord l)
    {hQ : IsSidedClass m S Q} {hR : HasReferences m Q a₀ b₀} {hQ₁ : IsSidedClass m S₁ Q₁}
    {hR₁ : HasReferences m Q₁ a₁ b₁}
    (H : ∀ X : SurfaceMotion E, X.IsTrivial → X.Carries m S Q a₀ b₀ S Q a₀ b₀)
    {v : CircleVertex m f S Q a₀ b₀} {v' : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'}
    {v₁ : CircleVertex m f S₁ Q₁ a₁ b₁}
    {v₁' : CircleVertex (E := N.model hc) m f S₁' Q₁' a₁' b₁'} {g g₁}
    (hg : IsBend L hQ hR hB hQ' hR' v v' g) (hg₁ : IsBend L hQ₁ hR₁ hB₁ hQ₁' hR₁' v₁ v₁' g₁) :
    g ≫ (moveIso hC' hQ' hR' hQ₁' hR₁' v' v₁').hom =
      (moveIso hC hQ hR hQ₁ hR₁ v v₁).hom ≫ g₁ := by
  obtain ⟨u, hu⟩ := v.exists_isGood hQ hR H hL
  obtain ⟨M, h, h₁, hV, hA⟩ := hu.exists_movedPath hX hT hC
  have key := IsBendHom.comp_moveIso hT (SurfaceMotion.shrunk hT hN hX) hXo hXn hC hC' hS₁' M
    (h.shrunk hN) (h₁.shrunk hN) hV hA (hg _ h _) (hg₁ _ h₁ _)
  rw [moveIso_eq hC hQ hR hQ₁ hR₁ v v₁ M]
  exact comp_of_comp ((vertexIso_comp hQ hR v M.source v).trans
    (congrArg Iso.hom (vertexIso_self hQ hR v))) key

end FurtherProofs.FloerNaturality
