/-
Maps between diagrams that contain the sides of the braid-like third move in standard position.
-/
import Canon.Lemmas.FloerLinks.MoveStep.LocalMaps
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveMatched
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveStrips
import Canon.Lemmas.FloerLinks.TraceUnique

/-!
# Maps of the braid-like third move in standard position

Two diagrams that are the two sides of the standard third move in the disc and agree outside read
among five crossings as the two cubes there.  So equivalences between the cubes, between the
straight foams, are chain maps inverse up to homotopy made of pieces in the disc, one list for
every surrounding.  Between the resolutions oriented inside they are the straight foam, whose
piece is three strips.

* `FloerLinks.ThirdMove.stateSpaceEquiv_renaming_trans`: straight foams compose.
* `FloerLinks.ThirdMove.exists_isHomotopyInverse_conj`: equivalences between the families of
  the two cubes give chain maps between two diagrams that read as they do.
* `FloerLinks.ThirdMove.isLocalMapWith_conj`: maps read among five crossings are local.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.BraidModel FoamCat

namespace FloerLinks.ThirdMove

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

/-- The straight foam of a renaming is a trace of the constant isotopy. -/
theorem isTraceFoam_renaming {Γ Γ' : PlaneWeb} {p : Fin Γ'.numEdges → Fin Γ.numEdges}
    (h : IsSubdivision Γ Γ' p)
    (hends : ∀ e', Γ'.tail e' = Γ.tail (p e') ∧ Γ'.head e' = Γ.head (p e')) :
    IsTraceFoam PlaneIsotopy.refl h.downFoam := by
  refine ⟨fun _ => rfl, ?_⟩
  rw [foamSupport_downFoam_renaming h hends]
  ext ⟨x, z⟩
  exact ⟨fun ⟨hx, hz⟩ => ⟨hz, x, hx, rfl⟩, fun ⟨hz, _, hy, e⟩ => ⟨e ▸ hy, hz⟩⟩

/-- **Straight foams compose**, as maps of state spaces. -/
theorem stateSpaceEquiv_renaming_trans {Γ Γ' Γ'' : PlaneWeb}
    {p₁ : Fin Γ'.numEdges → Fin Γ.numEdges} (h₁ : IsSubdivision Γ Γ' p₁)
    (hends₁ : ∀ e', Γ'.tail e' = Γ.tail (p₁ e') ∧ Γ'.head e' = Γ.head (p₁ e'))
    {p₂ : Fin Γ'.numEdges → Fin Γ''.numEdges} (h₂ : IsSubdivision Γ'' Γ' p₂)
    (hends₂ : ∀ e', Γ'.tail e' = Γ''.tail (p₂ e') ∧ Γ'.head e' = Γ''.head (p₂ e'))
    {p₃ : Fin Γ''.numEdges → Fin Γ.numEdges} (h₃ : IsSubdivision Γ Γ'' p₃)
    (hends₃ : ∀ e', Γ''.tail e' = Γ.tail (p₃ e') ∧ Γ''.head e' = Γ.head (p₃ e'))
    (x : StateSpace N ℤ Γ) :
    h₂.stateSpaceEquiv (N := N) (k := ℤ) (h₃.stateSpaceEquiv (N := N) (k := ℤ) x) =
      h₁.stateSpaceEquiv (N := N) (k := ℤ) x := by
  have hs : IsTraceFoam PlaneIsotopy.refl (h₃.downFoam.stack h₂.downFoam) := by
    refine ⟨isUndecorated_stack (fun _ => rfl) (fun _ => rfl), ?_⟩
    rw [foamSupport_stack, foamSupport_downFoam_renaming h₃ hends₃,
      foamSupport_downFoam_renaming h₂ hends₂, webSupport_renaming h₃ hends₃]
    ext ⟨y, z⟩
    constructor
    · rintro (⟨⟨a, b⟩, ⟨ha, hb⟩, e⟩ | ⟨⟨a, b⟩, ⟨ha, hb⟩, e⟩) <;>
        simp only [lowerHalf, upperHalf, Prod.ext_iff] at e <;>
        exact ⟨⟨by linarith [e.2, hb.1, hb.2], by linarith [e.2, hb.1, hb.2]⟩,
          a, ha, Prod.ext e.1.1 e.1.2⟩
    · rintro ⟨⟨h0, h1⟩, a, ha, e⟩
      rcases le_total z (1 / 2) with h | h
      · exact Or.inl ⟨(a, 2 * z), ⟨ha, by linarith, by linarith⟩,
          Prod.ext e (show 2 * z / 2 = z by ring)⟩
      · exact Or.inr ⟨(a, 2 * z - 1), ⟨ha, by linarith, by linarith⟩,
          Prod.ext e (show (2 * z - 1 + 1) / 2 = z by ring)⟩
  have key := Trace.foamMap_eq_of_isTraceFoam (N := N) (k := ℤ) PlaneIsotopy.refl hs
    (isTraceFoam_renaming h₁ hends₁)
  rw [foamMap_stack] at key
  exact LinearMap.congr_fun key x

/-- Straight foams to equal states, the second undone, make the straight foam across. -/
theorem stateSpaceEquiv_symm_stateCast {D : DrawnDiagram} {s s' : D.State} (e : s = s')
    {Γ Γ'' : PlaneWeb} {p₁ : Fin (D.resolution s).numEdges → Fin Γ.numEdges}
    (h₁ : IsSubdivision Γ (D.resolution s) p₁)
    (hends₁ : ∀ e', (D.resolution s).tail e' = Γ.tail (p₁ e') ∧
      (D.resolution s).head e' = Γ.head (p₁ e'))
    {p₂ : Fin (D.resolution s').numEdges → Fin Γ''.numEdges}
    (h₂ : IsSubdivision Γ'' (D.resolution s') p₂)
    (hends₂ : ∀ e', (D.resolution s').tail e' = Γ''.tail (p₂ e') ∧
      (D.resolution s').head e' = Γ''.head (p₂ e'))
    {p₃ : Fin Γ''.numEdges → Fin Γ.numEdges} (h₃ : IsSubdivision Γ Γ'' p₃)
    (hends₃ : ∀ e', Γ''.tail e' = Γ.tail (p₃ e') ∧ Γ''.head e' = Γ.head (p₃ e'))
    (x : StateSpace N ℤ Γ) :
    (h₂.stateSpaceEquiv (N := N) (k := ℤ)).symm
        (stateCast N ℤ e (h₁.stateSpaceEquiv (N := N) (k := ℤ) x)) =
      StateSpace.foamMap N ℤ h₃.downFoam x := by
  subst e
  rw [LinearEquiv.symm_apply_eq]
  exact (stateSpaceEquiv_renaming_trans h₁ hends₁ h₂ hends₂ h₃ hends₃ x).symm

/-- The corner with the choices of a state inside. -/
noncomputable def cornerOf (a : ℕ → ℕ) : BraidCorner :=
  maskCorner fun i => if a i = 0 then 0 else 1

/-- Without thick edges it is the corner without. -/
theorem cornerOf_eq_none {a : ℕ → ℕ} (h : ∀ i, a i = 0) : cornerOf a = .none := by
  refine BraidCorner.maskEquiv.injective ((mask_maskCorner _).trans ?_)
  funext i
  rw [if_pos (h i)]
  fin_cases i <;> rfl

section Pair

variable {l l' : Bool} {E E' : DrawnDiagram} {P : Placed}
  (hs : SameInside (side l) E disc 0 P.m) (hA : AgreeOutside E P.E disc P.m)
  (hs' : SameInside (side l') E' disc 0 P.m) (hA' : AgreeOutside E' P.E disc P.m)

include hs hA in
/-- It is the corner of a state's choices inside. -/
theorem cornerOf_innerState (o : Fin P.m → Fin 2) (v : Fin 3 → Fin 2) :
    cornerOf (innerState E P.m (sideState hs hA o v)) = maskCorner v := by
  refine congrArg maskCorner (funext fun i => ?_)
  rw [innerState_splitSide, dif_pos i.isLt]
  simp only [Fin.eta]
  generalize v i = a
  fin_cases a <;> rfl

/-- States agree outside exactly when their outer choices do. -/
theorem sameOuter_side_iff (o o' : Fin P.m → Fin 2) (v v' : Fin 3 → Fin 2) :
    SameOuter E E' P.m (sideState hs hA o v) (sideState hs' hA' o' v') ↔ o = o' := by
  constructor
  · intro h
    funext c
    exact Fin.ext (((val_splitState hA.2.2.2.1 (splitSide hs) (o, v) (.inl c)).symm.trans
      (h (splitSide hs (.inl c)) (splitSide hs' (.inl c)) rfl c.isLt)).trans
        (val_splitState hA'.2.2.2.1 (splitSide hs') (o', v') (.inl c)))
  · rintro rfl d d' e hd
    rw [show d = splitSide hs (.inl ⟨d, hd⟩) from Fin.ext rfl,
      show d' = splitSide hs' (.inl ⟨d, hd⟩) from Fin.ext e.symm]
    exact (val_splitState hA.2.2.2.1 (splitSide hs) (o, v) _).trans
      (val_splitState hA'.2.2.2.1 (splitSide hs') (o, v') (.inl ⟨d, hd⟩)).symm

set_option maxHeartbeats 1000000 in
/-- **An equivalence between the families of the cubes of a placed diagram gives chain maps**
between two diagrams that read as they do, inverse up to homotopy, whose components are those of
the equivalence read back. -/
theorem exists_isHomotopyInverse_conj (hAE : AgreeOutside E E' disc P.m)
    {e : ∀ (o : Fin P.m → Fin 2) x y,
      CornerSpace P.uncoloured P.split (braidThree l) N ℤ o x →ₗ[SymPoly N ℤ]
        CornerSpace P.uncoloured P.split (braidThree l') N ℤ o y}
    {e' : ∀ (o : Fin P.m → Fin 2) x y,
      CornerSpace P.uncoloured P.split (braidThree l') N ℤ o x →ₗ[SymPoly N ℤ]
        CornerSpace P.uncoloured P.split (braidThree l) N ℤ o y}
    (hP : IsEquivalencePair (cubeFamily P.uncoloured P.split (braidThree l) N ℤ)
      (cubeFamily P.uncoloured P.split (braidThree l') N ℤ) (fun o => crossMap (e o))
      fun o => crossMap (e' o)) :
    ∃ (F : GradedChainMap N E E' 0) (G : GradedChainMap N E' E 0), F.IsHomotopyInverse G ∧
      (∀ r r', F.component r r' = chainComponent hA.2.2.2.1 (splitSide hs) hA'.2.2.2.1
        (splitSide hs') (fun o => (familyIso hs' hA' N o).toLinearMap ∘ₗ crossMap (e o) ∘ₗ
          (familyIso hs hA N o).symm.toLinearMap) r r') ∧
      ∀ r r', G.component r r' = chainComponent hA'.2.2.2.1 (splitSide hs') hA.2.2.2.1
        (splitSide hs) (fun o => (familyIso hs hA N o).toLinearMap ∘ₗ crossMap (e' o) ∘ₗ
          (familyIso hs' hA' N o).symm.toLinearMap) r r' := by
  obtain ⟨hf, hg, cf, cg, ⟨u, hu, hgf⟩, w, hw, hfg⟩ :=
    hP.conj (isNatural_familyIso hs hA) (isNatural_familyIso hs' hA')
  have hsign : ∀ c, E'.IsPositive (splitSide hs' (.inl c)) ↔
      E.IsPositive (splitSide hs (.inl c)) := fun c => by
    obtain ⟨q₁, q₂, q₃, q₄⟩ := hAE.2.2.2.2.2.2.2.2 (splitSide hs (.inl c))
      (splitSide hs' (.inl c)) rfl c.isLt
    exact (node_congr q₁ q₂ q₃ q₄).2.symm
  exact exists_isHomotopyInverse_component hA.2.2.2.1 (splitSide hs) hA'.2.2.2.1 (splitSide hs')
    hsign hf cf hg cg hu hgf hw hfg

/-- **Maps read among five crossings are made of pieces**, when their components are. -/
theorem isLocalMapWith_conj {e : ∀ (o : Fin P.m → Fin 2) x y,
      CornerSpace P.uncoloured P.split (braidThree l) N ℤ o x →ₗ[SymPoly N ℤ]
        CornerSpace P.uncoloured P.split (braidThree l') N ℤ o y}
    {f : GradedChainMap N E E' 0}
    (hf : ∀ r r', f.component r r' = chainComponent hA.2.2.2.1 (splitSide hs) hA'.2.2.2.1
      (splitSide hs') (fun o => (familyIso hs' hA' N o).toLinearMap ∘ₗ crossMap (e o) ∘ₗ
        (familyIso hs hA N o).symm.toLinearMap) r r')
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    (ht : ∀ o v v', IsPieceSum disc
      (tf (innerState E P.m (sideState hs hA o v)) (innerState E' P.m (sideState hs' hA' o v')))
      ((readIso hs' hA' N o v').symm.toLinearMap ∘ₗ e o (maskCorner v) (maskCorner v') ∘ₗ
        (readIso hs hA N o v).toLinearMap)) :
    IsLocalMapWith disc P.m tf f := by
  intro r r'
  obtain ⟨⟨o, v⟩, rfl⟩ := (splitState hA.2.2.2.1 (splitSide hs)).surjective r
  obtain ⟨⟨o', v'⟩, rfl⟩ := (splitState hA'.2.2.2.1 (splitSide hs')).surjective r'
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · exact (hf _ _).trans (chainComponent_eq_zero _ _ _ _
      (fun e => hne ((sameOuter_side_iff hs hA hs' hA' o o' v v').2 e.symm)) v v')
  · obtain rfl := (sameOuter_side_iff hs hA hs' hA' o o' v v').1 heq
    obtain ⟨-, W, hW, hsum⟩ := ht o v v'
    refine ⟨W, hW, Eq.trans ?_ hsum⟩
    refine LinearMap.ext fun a => (LinearMap.congr_fun (hf _ _) a).trans
      ((chainComponent_apply _ _ _ _ o v v' a).trans ((congrArg₂ (· • ·)
        (congrArg₂ (· * ·) (splitSign_eq_one _ _ (val_splitSide hs) _)
          (splitSign_eq_one _ _ (val_splitSide hs') _)) rfl).trans ?_))
    simp only [mul_one, one_smul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, familyIso_apply]
    rw [familyIso_symm_single, crossMap_single]

/-- **Composites of straight foams and pieces are pieces.** -/
theorem isPieceSum_readComp {o : Fin P.m → Fin 2} {v v' : Fin 3 → Fin 2}
    {L₁ L L₂ : List (LocalTerm N)}
    (h₁ : IsPieceSum disc L₁ (readIso hs hA N o v).toLinearMap)
    {φ : CornerSpace P.uncoloured P.split (braidThree l) N ℤ o (maskCorner v) →ₗ[SymPoly N ℤ]
      CornerSpace P.uncoloured P.split (braidThree l') N ℤ o (maskCorner v')}
    (h : IsPieceSum disc L φ)
    (h₂ : IsPieceSum disc L₂ (readIso hs' hA' N o v').symm.toLinearMap)
    (hsupp : webSupport (P.E.resolution (readState l P o v)) =
      webSupport (E.resolution (sideState hs hA o v))) :
    IsPieceSum disc (stackTerms (stackTerms L₁ L) L₂) ((readIso hs' hA' N o v').symm.toLinearMap ∘ₗ
      φ ∘ₗ (readIso hs hA N o v).toLinearMap) :=
  (h₁.comp h (congrArg (· \ interior disc) hsupp)).comp h₂
    (((isPlacedWeb_corner l' (maskCorner v')).sdiff_eq
      (isPlacedWeb_corner l (maskCorner v)) P o).trans (congrArg (· \ interior disc) hsupp))

set_option maxHeartbeats 4000000 in
/-- **Between the resolutions oriented inside** the identification read back is the piece of the
straight foam. -/
theorem isPieceSum_readComp_none (hAE : AgreeOutside E E' disc P.m) (hg : isWeb (stateWeb 0) = true)
    {o : Fin P.m → Fin 2}
    {e : ∀ x y, CornerSpace P.uncoloured P.split (braidThree l) N ℤ o x →ₗ[SymPoly N ℤ]
      CornerSpace P.uncoloured P.split (braidThree l') N ℤ o y}
    (he : ∃ h, e .none .none = (stateCast N ℤ h).toLinearMap)
    {v v' : Fin 3 → Fin 2} (hv : maskCorner v = .none) (hv' : maskCorner v' = .none) :
    IsPieceSum disc [straightTerm N hg] ((readIso hs' hA' N o v').symm.toLinearMap ∘ₗ
      e (maskCorner v) (maskCorner v') ∘ₗ (readIso hs hA N o v).toLinearMap) := by
  obtain ⟨hin, -⟩ := innerSegments_read hs hA o v
  obtain ⟨hin', -⟩ := innerSegments_read hs' hA' o v'
  have hstd : innerSegments disc (E.resolution (sideState hs hA o v)) =
      {s | ∃ y, innerThickness (stateWeb 0) y ≠ 0 ∧
        s = (intPoint (innerTail y), intPoint (innerHead y),
          innerThickness (stateWeb 0) y)} := by
    rw [hin, hv]
    cases l <;> rfl
  obtain ⟨p₃, h₃, hends₃⟩ := exists_renaming_resolution hAE
    ((sameOuter_side_iff hs hA hs' hA' o o v v').2 rfl)
    (hstd.trans (by rw [hin', hv']; cases l' <;> rfl))
  have hcast : ∀ x y (_ : x = BraidCorner.none) (_ : y = BraidCorner.none),
      ∃ h : localState P.uncoloured P.split o (x.choice (braidThree l)) =
        localState P.uncoloured P.split o (y.choice (braidThree l')),
        e x y = (stateCast N ℤ h).toLinearMap := by
    rintro _ _ rfl rfl
    exact he
  obtain ⟨hst, hcomp⟩ := hcast _ _ hv hv'
  have hmap : (readIso hs' hA' N o v').symm.toLinearMap ∘ₗ e (maskCorner v) (maskCorner v') ∘ₗ
      (readIso hs hA N o v).toLinearMap = StateSpace.foamMap N ℤ h₃.downFoam := by
    have spec := (exists_renaming_resolution hA (sameOuter_read hs hA o v)
      (innerSegments_read hs hA o v).2.symm).choose_spec
    have spec' := (exists_renaming_resolution hA' (sameOuter_read hs' hA' o v')
      (innerSegments_read hs' hA' o v').2.symm).choose_spec
    rw [hcomp]
    refine LinearMap.ext fun a => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, readIso, readIso]
    exact stateSpaceEquiv_symm_stateCast hst spec.1 spec.2 spec'.1 spec'.2 h₃ hends₃ a
  rw [hmap]
  exact isPieceSum_straightTerm N hg h₃ hends₃
    (isClearOutside_resolution convex_disc nonempty_interior_disc hA.2.2.2.2.2.1
      (hasClearSegments_of_strictConvex (strictConvex_roundDisc _ _) hA.2.2.2.2.2.1) _) hstd

end Pair

end FloerLinks.ThirdMove
