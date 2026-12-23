/-
The chain maps of a passage between switched sides.
-/
import Canon.Lemmas.FloerLinks.Window.OutsideLinear
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.PassageTerms
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.SwitchedTransport
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.TwinComponents
import Canon.Lemmas.FurtherProofs.LasagnaBraid.SweepParts

/-!
# The maps of a passage between switched sides

Whatever lies outside, the maps of switched cubes read back between two switched sides that agree
outside the disc: one list of pieces for each sign of the moving crossing, one piece of discs
between the choices oriented inside, and no component but the read back ones, so they keep the
waiting crossings, do not lower the degree at the moving one and are inverse on its smoothed part.

* `KhovanovStudies.LasagnaBraid.component_switched`: the components read back.
* `KhovanovStudies.LasagnaBraid.IsPassageMaps`: what the maps do, with
  `isPassageMaps_of_switched` and `exists_passageMaps`.
* `KhovanovStudies.LasagnaBraid.IsPassageMaps.isPairMonotone`: monotone at a pair.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.BraidCorner GlFoam.BraidModel FoamCat
open FloerLinks FloerLinks.ThirdMove FurtherProofs.LasagnaBraid

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
-- the chains are products of state spaces, whose instances are slow to unify

variable {N : ℕ}

/-- A map is given by its components. -/
theorem crossMap_cornerComponent {R : Type} [CommRing R] {S S' : BraidCorner → Type}
    [∀ x, AddCommGroup (S x)] [∀ x, Module R (S x)] [∀ x, AddCommGroup (S' x)]
    [∀ x, Module R (S' x)] (f : (∀ x, S x) →ₗ[R] ∀ y, S' y) :
    crossMap (cornerComponent f) = f :=
  LinearMap.pi_ext fun x v => funext fun y => (crossMap_single (cornerComponent f) x v y).trans rfl

/-- What the maps of a passage of the crossing `m + i` to `m + j` of sign `s` do: made of the
pieces `tf`, one piece `T` between the choices oriented inside, no component that changes the
choices outside or lowers the degree at the moving crossing, and inverse where it is smoothed. -/
structure IsPassageMaps (s : Bool) (m : ℕ) (i j : Fin 3)
    (tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)) (D D' : DrawnDiagram)
    (F : GradedChainMap N D D' 0) (G : GradedChainMap N D' D 0) : Prop where
  /-- The map is made of the pieces. -/
  isLocal : IsLocalMapWith disc m tf F
  /-- The map keeps the choices outside and the degree at the moving crossing does not fall. -/
  forward : ∀ r r', F.component r r' ≠ 0 → SameOuter D D' m r r' ∧
    ¬ (s = false ∧ innerState D m r i = 0 ∧ innerState D' m r' j ≠ 0 ∨
      s = true ∧ innerState D m r i ≠ 0 ∧ innerState D' m r' j = 0)
  /-- So does the map back. -/
  backward : ∀ r' r, G.component r' r ≠ 0 → SameOuter D' D m r' r ∧
    ¬ (s = false ∧ innerState D' m r' j = 0 ∧ innerState D m r i ≠ 0 ∨
      s = true ∧ innerState D' m r' j ≠ 0 ∧ innerState D m r i = 0)
  /-- There and back is one where the moving crossing is smoothed. -/
  there_back : ∀ r r'', innerState D m r i = 0 → innerState D m r'' i = 0 →
    (FoamKom.compose F G).component r r'' = (FoamKom.identity N D).component r r''

variable {l l' : Bool} {E E' : DrawnDiagram} {P : Placed}
  (hs : SameInside (side l) E disc 0 P.m) (hA : AgreeOutside E P.E disc P.m) (w : Fin 3 → Bool)
  (hs' : SameInside (side l') E' disc 0 P.m) (hA' : AgreeOutside E' P.E disc P.m)
  (w' : Fin 3 → Bool)
  {Φ : ∀ o, (∀ x, PlacedSpace P N l o x) →ₗ[SymPoly N ℤ] ∀ y, PlacedSpace P N l' o y}
  {F : GradedChainMap N (switchedSide E P.m w) (switchedSide E' P.m w') 0}

section Components

variable (hF : ∀ r r', F.component r r' = FoamCat.chainComponent (isUncoloured_switchedSide hA w)
  (switchedSplit hs w) (isUncoloured_switchedSide hA' w') (switchedSplit hs' w')
  (fun o => (switchedIso hs' hA' w' N o).toLinearMap ∘ₗ crossMap (cornerComponent (Φ o)) ∘ₗ
    (switchedIso hs hA w N o).symm.toLinearMap) r r')

include hF in
/-- **The components are those of the map of cubes, read back.** -/
theorem component_switched (o : Fin P.m → Fin 2) (v v' : Fin 3 → Fin 2) :
    F.component (switchedState hs hA w o v) (switchedState hs' hA' w' o v') =
      (switchedRead hs' hA' w' N o v').symm.toLinearMap ∘ₗ
        cornerComponent (Φ o) (maskCorner v) (maskCorner v') ∘ₗ
          (switchedRead hs hA w N o v).toLinearMap := by
  have hsign : splitSign (isUncoloured_switchedSide hA w) (switchedSplit hs w) (o, v) *
      splitSign (isUncoloured_switchedSide hA' w') (switchedSplit hs' w') (o, v') = 1 := by
    rw [splitSign_eq_one (isUncoloured_switchedSide hA w) (switchedSplit hs w)
        (fun z => val_splitSide hs z),
      splitSign_eq_one (isUncoloured_switchedSide hA' w') (switchedSplit hs' w')
        (fun z => val_splitSide hs' z), one_mul]
  refine LinearMap.ext fun a => (LinearMap.congr_fun (hF _ _) a).trans
    ((FoamCat.chainComponent_apply _ _ _ _ o v v' a).trans ?_)
  rw [hsign, one_smul]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, switchedIso_apply]
  rw [switchedIso_symm_single, crossMap_single]

/-- States of switched sides agree outside when their outer choices are one. -/
theorem sameOuter_switched (o : Fin P.m → Fin 2) (v v' : Fin 3 → Fin 2) :
    SameOuter (switchedSide E P.m w) (switchedSide E' P.m w') P.m
      (switchedState hs hA w o v) (switchedState hs' hA' w' o v') := by
  rw [switchedState_eq hs hA w o v, switchedState_eq hs' hA' w' o v']
  exact (sameOuter_switchAt _ _ _ _ _).2 ((sameOuter_side_iff hs hA hs' hA' o o v v').2 rfl)

/-- The corner of the choices inside of a state of a switched side. -/
theorem cornerOf_switchedState (o : Fin P.m → Fin 2) (v : Fin 3 → Fin 2) :
    cornerOf (innerState (switchedSide E P.m w) P.m (switchedState hs hA w o v)) =
      maskCorner v := by
  rw [switchedState_eq hs hA w o v]
  exact cornerOf_innerState hs hA o v

include hF in
/-- **No component but the read back ones.** -/
theorem component_switched_ne_zero {r : (switchedSide E P.m w).State}
    {r' : (switchedSide E' P.m w').State} (hne : F.component r r' ≠ 0) :
    SameOuter (switchedSide E P.m w) (switchedSide E' P.m w') P.m r r' ∧
      ∃ o, cornerComponent (Φ o) (cornerOf (innerState (switchedSide E P.m w) P.m r))
        (cornerOf (innerState (switchedSide E' P.m w') P.m r')) ≠ 0 := by
  obtain ⟨⟨o, v⟩, rfl⟩ :=
    (splitState (isUncoloured_switchedSide hA w) (switchedSplit hs w)).surjective r
  obtain ⟨⟨o', v'⟩, rfl⟩ :=
    (splitState (isUncoloured_switchedSide hA' w') (switchedSplit hs' w')).surjective r'
  obtain rfl : o' = o := by
    by_contra ho
    exact hne ((hF _ _).trans (FoamCat.chainComponent_eq_zero _ _ _ _ ho v v'))
  refine ⟨sameOuter_switched hs hA w hs' hA' w' o' v v', o', fun h0 => hne ?_⟩
  rw [cornerOf_switchedState hs hA w, cornerOf_switchedState hs' hA' w'] at h0
  rw [component_switched hs hA w hs' hA' w' hF, h0, LinearMap.zero_comp, LinearMap.comp_zero]

variable {Ψ : ∀ o, (∀ y, PlacedSpace P N l' o y) →ₗ[SymPoly N ℤ] ∀ x, PlacedSpace P N l o x}
  {G : GradedChainMap N (switchedSide E' P.m w') (switchedSide E P.m w) 0}
  (hG : ∀ r r', G.component r r' = FoamCat.chainComponent (isUncoloured_switchedSide hA' w')
    (switchedSplit hs' w') (isUncoloured_switchedSide hA w) (switchedSplit hs w)
    (fun o => (switchedIso hs hA w N o).toLinearMap ∘ₗ crossMap (cornerComponent (Ψ o)) ∘ₗ
      (switchedIso hs' hA' w' N o).symm.toLinearMap) r r')

include hF hG in
/-- **There and back is one** where it is in the cubes. -/
theorem compose_component_switched (i : Fin 3)
    (hback : ∀ o x z, x.mask i = 0 → z.mask i = 0 →
      cornerComponent (Ψ o ∘ₗ Φ o) x z = cornerComponent LinearMap.id x z)
    (r r'' : (switchedSide E P.m w).State)
    (hr : innerState (switchedSide E P.m w) P.m r i = 0)
    (hr'' : innerState (switchedSide E P.m w) P.m r'' i = 0) :
    (FoamKom.compose F G).component r r'' =
      (FoamKom.identity N (switchedSide E P.m w)).component r r'' := by
  classical
  obtain ⟨⟨o, v⟩, rfl⟩ :=
    (splitState (isUncoloured_switchedSide hA w) (switchedSplit hs w)).surjective r
  obtain ⟨⟨o'', v''⟩, rfl⟩ :=
    (splitState (isUncoloured_switchedSide hA w) (switchedSplit hs w)).surjective r''
  have hF0 : ∀ o o' u u', o' ≠ o →
      F.component (switchedState hs hA w o u) (switchedState hs' hA' w' o' u') = 0 :=
    fun o o' u u' ho => (hF _ _).trans (FoamCat.chainComponent_eq_zero _ _ _ _ ho u u')
  have hG0 : ∀ o o' u u', o' ≠ o →
      G.component (switchedState hs' hA' w' o u) (switchedState hs hA w o' u') = 0 :=
    fun o o' u u' ho => (hG _ _).trans (FoamCat.chainComponent_eq_zero _ _ _ _ ho u u')
  have hinj : switchedState hs hA w o v = switchedState hs hA w o'' v'' → o = o'' ∧ v = v'' :=
    fun e => Prod.mk.injEq .. ▸
      (splitState (isUncoloured_switchedSide hA w) (switchedSplit hs w)).injective e
  rw [Sweep.component_of_comp F G (FoamKom.compose F G) fun _ => rfl, Window.component_identity,
    Sweep.matrixComp,
    ← (splitState (isUncoloured_switchedSide hA' w') (switchedSplit hs' w')).sum_comp,
    Fintype.sum_prod_type,
    Finset.sum_eq_single o (fun o' _ ho => Finset.sum_eq_zero fun v' _ => by
      rw [hF0 o o' v v' ho, LinearMap.comp_zero]) (by simp)]
  by_cases ho : o'' = o
  swap
  · refine Eq.trans ?_ (dif_neg fun e => ho (hinj e).1.symm).symm
    exact Finset.sum_eq_zero fun v' _ => by rw [hG0 o o'' v' v'' ho, LinearMap.zero_comp]
  obtain rfl := ho.symm
  have hmask : ∀ u, innerState (switchedSide E P.m w) P.m (switchedState hs hA w o u) i = 0 →
      (maskCorner u).mask i = 0 := fun u hu => by
    rw [← cornerOf_switchedState hs hA w o u, mask_cornerOf, if_pos hu]
  have key : ∑ v', G.component (switchedState hs' hA' w' o v') (switchedState hs hA w o v'') ∘ₗ
      F.component (switchedState hs hA w o v) (switchedState hs' hA' w' o v') =
      (switchedRead hs hA w N o v'').symm.toLinearMap ∘ₗ
        cornerComponent (LinearMap.id : (∀ x, PlacedSpace P N l o x) →ₗ[SymPoly N ℤ]
          ∀ x, PlacedSpace P N l o x) (maskCorner v) (maskCorner v'') ∘ₗ
          (switchedRead hs hA w N o v).toLinearMap := by
    rw [← hback o _ _ (hmask v hr) (hmask v'' hr''), cornerComponent_comp,
      ← BraidCorner.maskEquiv.symm.sum_comp]
    refine LinearMap.ext fun a => ?_
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_sum]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [component_switched hs hA w hs' hA' w' hF, component_switched hs' hA' w' hs hA w hG]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rfl
  refine key.trans ?_
  by_cases hv : v = v''
  · subst hv
    refine Eq.trans ?_ (dif_pos rfl).symm
    rw [cornerComponent_id_self]
    exact LinearMap.ext fun a => (switchedRead hs hA w N o v).symm_apply_apply a
  · refine Eq.trans ?_ (dif_neg fun e => hv (hinj e).2).symm
    rw [cornerComponent_id_of_ne (show maskCorner v ≠ maskCorner v'' from
        fun e => hv (BraidCorner.maskEquiv.symm.injective e)),
      LinearMap.zero_comp, LinearMap.comp_zero]

end Components

set_option maxHeartbeats 4000000 in
-- the components are read through switched families, which are slow to unify
/-- Switched positive sides that agree outside have the maps of a passage, and the lists read
back. -/
theorem isPassageMaps_of_switched {l : Bool} {i j : Fin 3} {v v' : Bool → Fin 3 → Bool}
    {Φ : Bool → ∀ (P : Placed) o, (∀ x, PlacedSpace P N l o x) →ₗ[SymPoly N ℤ]
      ∀ y, PlacedSpace P N (!l) o y}
    {Ψ : Bool → ∀ (P : Placed) o, (∀ y, PlacedSpace P N (!l) o y) →ₗ[SymPoly N ℤ]
      ∀ x, PlacedSpace P N l o x}
    {L : Bool → BraidCorner → BraidCorner → List (LocalTerm N)}
    (hp : IsPassagePair l i j v v' Φ Ψ L) {R R' : BraidCorner → List (LocalTerm N)}
    (hR : ∀ x (E : DrawnDiagram) (P : Placed) (hs : SameInside (side l) E disc 0 P.m)
      (hA : AgreeOutside E P.E disc P.m) (o : Fin P.m → Fin 2) (u : Fin 3 → Fin 2),
      maskCorner u = x → IsPieceSum disc (R x) (readIso hs hA N o u).toLinearMap ∧
        webSupport (P.E.resolution (readState l P o u)) =
          webSupport (E.resolution (sideState hs hA o u)))
    (hR' : ∀ x (E : DrawnDiagram) (P : Placed) (hs : SameInside (side (!l)) E disc 0 P.m)
      (hA : AgreeOutside E P.E disc P.m) (o : Fin P.m → Fin 2) (u : Fin 3 → Fin 2),
      maskCorner u = x → IsPieceSum disc (R' x) (readIso hs hA N o u).symm.toLinearMap)
    (hg : isWeb (stateWeb 0) = true) (s : Bool) {E E' : DrawnDiagram}
    (hs : SameInside (side l) E disc 0 P.m) (hA : AgreeOutside E P.E disc P.m)
    (hs' : SameInside (side (!l)) E' disc 0 P.m) (hA' : AgreeOutside E' P.E disc P.m)
    (hAE : AgreeOutside E E' disc P.m) :
    ∃ F G, IsPassageMaps s P.m i j (passageTerms R R' (straightTerm N hg) (L s))
      (switchedSide E P.m (v s)) (switchedSide E' P.m (v' s)) F G := by
  have hP := hp.equiv s P
  rw [← show (fun o => crossMap (cornerComponent (Φ s P o))) = Φ s P from
      funext fun o => crossMap_cornerComponent _,
    ← show (fun o => crossMap (cornerComponent (Ψ s P o))) = Ψ s P from
      funext fun o => crossMap_cornerComponent _] at hP
  obtain ⟨F, G, -, hF, hG⟩ := exists_isHomotopyInverse_switched hs hA (v s)
    (fun o => (placedCube P N l o).toTwoWayCube)
    (fun o => placedCube_down P N l o) (fun o => placedCube_up P N l o) hs' hA' (v' s)
    (fun o => (placedCube P N (!l) o).toTwoWayCube)
    (fun o => placedCube_down P N (!l) o) (fun o => placedCube_up P N (!l) o) hAE
    (e := fun o => cornerComponent (Φ s P o)) (e' := fun o => cornerComponent (Ψ s P o))
    hP
  refine ⟨F, G, ?_, fun r r' hne => ?_, fun r' r hne => ?_,
    compose_component_switched hs hA (v s) hs' hA' (v' s) (Φ := Φ s P) (Ψ := Ψ s P) hF hG i
      fun o x z hx hz => hp.there_back s x z hx hz P o⟩
  · refine isLocalMapWith_switched hs hA (v s) hs' hA' (v' s) hF fun o u u' => ?_
    rw [passageTerms, cornerOf_innerState hs hA, cornerOf_innerState hs' hA']
    split_ifs with hcase
    · exact isPieceSum_switchedComp_none hs hA (v s) hs' hA' (v' s) hAE hg
        (e := cornerComponent (Φ s P o)) (hp.bottom s P o) hcase.1 hcase.2
    · obtain ⟨h₁, hsupp⟩ := hR _ E P hs hA o u rfl
      exact isPieceSum_switchedComp hs hA (v s) hs' hA' (v' s) h₁ (hp.terms s _ _ P o)
        (hR' _ E' P hs' hA' o u' rfl) hsupp
  · obtain ⟨hout, o, ho⟩ := component_switched_ne_zero hs hA (v s) hs' hA' (v' s)
      (Φ := Φ s P) hF hne
    refine ⟨hout, fun h => ho (hp.monotone s _ _ ?_ P o)⟩
    simp only [mask_cornerOf]
    rcases h with ⟨e, h₁, h₂⟩ | ⟨e, h₁, h₂⟩
    · exact .inl ⟨e, by rw [if_pos h₁, if_neg h₂]; decide⟩
    · exact .inr ⟨e, by rw [if_neg h₁, if_pos h₂]; decide⟩
  · obtain ⟨hout, o, ho⟩ := component_switched_ne_zero hs' hA' (v' s) hs hA (v s)
      (Φ := Ψ s P) hG hne
    refine ⟨hout, fun h => ho (hp.monotone_back s _ _ ?_ P o)⟩
    simp only [mask_cornerOf]
    rcases h with ⟨e, h₁, h₂⟩ | ⟨e, h₁, h₂⟩
    · exact .inl ⟨e, by rw [if_pos h₁, if_neg h₂]; decide⟩
    · exact .inr ⟨e, by rw [if_neg h₁, if_pos h₂]; decide⟩

/-- **The maps of a passage in every surrounding**: lists that are one where the moving crossing
keeps its choice, one piece of discs between the choices oriented inside, and maps made of them. -/
theorem exists_passageMaps {l : Bool} {i j : Fin 3} {v v' : Bool → Fin 3 → Bool}
    {Φ : Bool → ∀ (P : Placed) o, (∀ x, PlacedSpace P N l o x) →ₗ[SymPoly N ℤ]
      ∀ y, PlacedSpace P N (!l) o y}
    {Ψ : Bool → ∀ (P : Placed) o, (∀ y, PlacedSpace P N (!l) o y) →ₗ[SymPoly N ℤ]
      ∀ x, PlacedSpace P N l o x}
    {L : Bool → BraidCorner → BraidCorner → List (LocalTerm N)}
    (hp : IsPassagePair l i j v v' Φ Ψ L) :
    ∃ tf : Bool → (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N),
      (∀ s a b, a i = b j → tf s a b = tf (!s) a b) ∧
      (∃ T : LocalTerm N, T.IsDiscs True ∧
        ∀ s a b, (∀ k, a k = 0) → (∀ k, b k = 0) → tf s a b = [T]) ∧
      ∀ s {E E' : DrawnDiagram} {m : ℕ}, AgreeOutside E E' disc m →
        IsSwitchedSide l (v s) E m → IsSwitchedSide (!l) (v' s) E' m →
        ∃ F G, IsPassageMaps s m i j (tf s) E E' F G := by
  choose R R' hR using exists_readTerms N
  have hg : isWeb (stateWeb 0) = true := isWeb_stateWeb (by norm_num)
  refine ⟨fun s => passageTerms (R l) (R' (!l)) (straightTerm N hg) (L s),
    fun s a b hab => passageTerms_congr (hp.cut s) hab,
    ⟨straightTerm N hg, ?_, fun s a b ha hb => passageTerms_none ha hb⟩,
    fun s {E E' m} hAE h h' => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := isDiscs_straightPiece (N := N) (g := stateWeb 0)
      (IsSubdivision.refl (standardPlaced.web (fun _ => 0) hg)) (fun _ => ⟨rfl, rfl⟩)
      (standardPlaced.isClearOutside_web _ hg) rfl (standardPlaced.innerSegments_web _ hg)
    exact ⟨h₁, h₂, fun x hx => ⟨(h₃ x hx).1, fun _ => (h₃ x hx).2 trivial⟩⟩
  · have hAU : AgreeOutside (switchAt E (switchedPlaces E m (v s)))
        (switchAt E' (switchedPlaces E' m (v' s))) disc m :=
      agreeOutside_switchAt hAE fun _ _ e hlt =>
        iff_of_false (fun hc => absurd (le_of_mem_switchedPlaces hc) (by omega))
          fun hc => absurd (le_of_mem_switchedPlaces hc) (by omega)
    obtain ⟨P, rfl, hA⟩ := exists_placed (E := switchAt E (switchedPlaces E m (v s))) h
      hAU.2.2.2.2.2.1 hAU.2.2.2.1
    have key := isPassageMaps_of_switched hp
      (fun x E P hs hA o u hu => ⟨(hR l x E P hs hA o u hu).1, (hR l x E P hs hA o u hu).2.2⟩)
      (fun x E P hs hA o u hu => (hR (!l) x E P hs hA o u hu).2.1) hg s
      (E := switchAt E (switchedPlaces E P.m (v s)))
      (E' := switchAt E' (switchedPlaces E' P.m (v' s))) h hA h' (hAU.symm.trans hA) hAU
    rw [switchedSide_switchAt, switchedSide_switchAt] at key
    exact key

/-- **Monotone at the pair** of the moving crossing and one outside. -/
theorem IsPassageMaps.isPairMonotone {s : Bool} {m : ℕ} {i j : Fin 3}
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {D D' : DrawnDiagram}
    {F : GradedChainMap N D D' 0} {G : GradedChainMap N D' D 0}
    (hM : IsPassageMaps s m i j tf D D' F G) (hA : AgreeOutside D D' disc m)
    {x y : Fin D.numCrossings}
    {x' y' : Fin D'.numCrossings} (hx : (x : ℕ) = m + i) (hx' : (x' : ℕ) = m + j)
    (hy : (y : ℕ) < m) (hy' : (y' : ℕ) = y) (hsx : D.crossingSign x = if s then -1 else 1)
    (hsx' : D'.crossingSign x' = if s then -1 else 1)
    (hsy : D'.crossingSign y' = D.crossingSign y) :
    IsPairMonotone x y x' y' F ∧ IsPairMonotone x' y' x y G := by
  have val : ∀ {E : DrawnDiagram} (c : Fin E.numCrossings) {k : Fin 3}, (c : ℕ) = m + k →
      ∀ r : E.State, innerState E m r k = r c := fun {E} c {k} hc r => by
    rw [show (k : ℕ) = (c : ℕ) - m by omega]
    exact innerState_eq_choice (by omega) r
  have two : ∀ {E : DrawnDiagram}, E.IsUncoloured → ∀ c (r : E.State), (r c : ℕ) < 2 :=
    fun {E} hE c r => by
    have := (r c).2
    have e1 : E.leftColour c = 1 := hE _
    have e2 : E.rightColour c = 1 := hE _
    omega
  refine ⟨⟨hsx'.trans hsx.symm, hsy, fun r r' hlt => ?_, fun r r' hne => ?_⟩,
    ⟨hsx.trans hsx'.symm, hsy.symm, fun r' r hlt => ?_, fun r' r hne => ?_⟩⟩
  · by_contra hne
    refine (hM.forward r r' hne).2 ?_
    simp only [Sweep.crossingDegree, hsx, hsx'] at hlt
    have := two hA.2.2.2.1 x r
    have := two hA.2.2.2.2.1 x' r'
    rw [val x hx r, val x' hx' r']
    cases s <;>
      simp only [Bool.false_eq_true, reduceCtorEq, if_false, if_true, true_and, false_and,
        false_or, or_false, one_mul, neg_mul, neg_neg] at hlt ⊢ <;> omega
  · simp only [Sweep.crossingDegree, hsy,
      show (r' y' : ℕ) = r y from ((hM.forward r r' hne).1 y y' hy'.symm hy).symm]
  · by_contra hne
    refine (hM.backward r' r hne).2 ?_
    simp only [Sweep.crossingDegree, hsx, hsx'] at hlt
    have := two hA.2.2.2.1 x r
    have := two hA.2.2.2.2.1 x' r'
    rw [val x hx r, val x' hx' r']
    cases s <;>
      simp only [Bool.false_eq_true, reduceCtorEq, if_false, if_true, true_and, false_and,
        false_or, or_false, one_mul, neg_mul, neg_neg] at hlt ⊢ <;> omega
  · simp only [Sweep.crossingDegree, hsy,
      show (r y : ℕ) = r' y' from ((hM.backward r' r hne).1 y' y hy' (hy' ▸ hy)).symm]

end KhovanovStudies.LasagnaBraid

end
