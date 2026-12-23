/-
Vanishing cycles and direct images along finite maps.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalSystemPullback
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OpenVanishingMap
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ResolvedCone

/-!
# Finite maps and vanishing cycles

Direct images of sheaves along finite maps are exact, and they commute with vanishing cycles.
-/

noncomputable section

namespace FurtherNotions.ChartMonodromy

/-!
### Direct images of sheaves along finite maps

Let `q : Z → Y` be a closed map with finite fibres from a Hausdorff space.  The stalk of a direct
image `q_* F` at `y` is the product of the stalks of `F` at the points over `y`.  So direct images
along `q` are exact, and they commute with base change.

#### Main results

* `FurtherNotions.ChartMonodromy.preservesEpimorphisms_pushforward`: direct images are exact.
* `FurtherNotions.ChartMonodromy.isIso_stalkTranspose_of_fibre`: base change.
-/

section FiniteDirectImage

open CategoryTheory Limits TopologicalSpace Opposite Topology TopCat.Sheaf.Microlocal

variable {k : Type} [Ring k] {Z Y : TopCat.{0}} {q : Z ⟶ Y} (hq : IsClosedMap q)

include hq in
/-- A property of the points near a fibre holds on the preimage of a neighbourhood. -/
theorem exists_opens_of_fibre {O : Set Z} (hO : IsOpen O) {y : Y} (h : ∀ z, q z = y → z ∈ O)
    {V : Opens Y} (hV : y ∈ V) : ∃ W ≤ V, y ∈ W ∧ ∀ z, q z ∈ W → z ∈ O := by
  obtain ⟨N, hN, hNo, hy⟩ := eventually_nhds_iff.1
    ((hq.eventually_nhds_fiber y fun z hz => hO.mem_nhds (h z hz)).and (V.2.mem_nhds hV))
  exact ⟨⟨N, hNo⟩, fun w hw => (hN w hw).2, hy, fun z hz => (hN _ hz).1 z rfl⟩

include hq in
/-- Sections with equal germs along a fibre agree near it. -/
theorem exists_res_eq_of_germ_eq {F : Z.Sheaf (ModuleCat.{0} k)} {V : Opens Y} {y : Y} (hV : y ∈ V)
    (s t : F.presheaf.obj (op ((Opens.map q).obj V)))
    (h : ∀ z (hz : q z ∈ V), q z = y → F.presheaf.germ ((Opens.map q).obj V) z hz s =
      F.presheaf.germ ((Opens.map q).obj V) z hz t) :
    ∃ (W : Opens Y) (i : W ⟶ V), y ∈ W ∧ F.presheaf.map ((Opens.map q).map i).op s =
      F.presheaf.map ((Opens.map q).map i).op t := by
  let O : Set Z := {z | ∃ hz : q z ∈ V, F.presheaf.germ ((Opens.map q).obj V) z hz s =
    F.presheaf.germ ((Opens.map q).obj V) z hz t}
  have hO : IsOpen O := by
    refine isOpen_iff_forall_mem_open.2 fun z ⟨hz, e⟩ => ?_
    obtain ⟨N, hN, i, j, e⟩ := F.presheaf.germ_eq z hz hz s t e
    refine ⟨N, fun w hw => ⟨i.le hw, ?_⟩, N.2, hN⟩
    exact TopCat.Presheaf.germ_ext F.presheaf N hw i j e
  obtain ⟨W, hW, hy, hWO⟩ := exists_opens_of_fibre hq hO (fun z hz => ⟨hz ▸ hV, h z _ hz⟩) hV
  refine ⟨W, homOfLE hW, hy, TopCat.Presheaf.section_ext F _ _ _ fun z hz => ?_⟩
  obtain ⟨hz', e⟩ := hWO z hz
  rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
  exact e

include hq in
/-- Arbitrary germs at the points of a fibre are the germs of one section near the fibre. -/
theorem exists_section_of_germs [T2Space Z] {F : Z.Sheaf (ModuleCat.{0} k)} {y : Y}
    (hf : (q ⁻¹' {y}).Finite) (a : ∀ z, F.presheaf.stalk z) {V : Opens Y} (hV : y ∈ V) :
    ∃ W ≤ V, y ∈ W ∧ ∃ s : F.presheaf.obj (op ((Opens.map q).obj W)), ∀ z (hz : q z ∈ W), q z = y →
      F.presheaf.germ ((Opens.map q).obj W) z hz s = a z := by
  obtain ⟨N, hN, hd⟩ := hf.t2_separation
  choose O hO s hs using fun z => F.presheaf.exists_germ_eq (a z)
  let A (z : q ⁻¹' {y}) : Opens Z := O z ⊓ ⟨N z, (hN z).2⟩
  obtain ⟨W, hW, hy, hWO⟩ := exists_opens_of_fibre hq (isOpen_iUnion fun z => (A z).2)
    (fun z hz => Set.mem_iUnion.2 ⟨⟨z, hz⟩, hO z, (hN z).1⟩) hV
  let B (z : q ⁻¹' {y}) : Opens Z := A z ⊓ (Opens.map q).obj W
  obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' B ((Opens.map q).obj W)
    (fun z => homOfLE inf_le_right) (fun z hz => by
      obtain ⟨w, hw⟩ := Set.mem_iUnion.1 (hWO z hz)
      exact Opens.mem_iSup.2 ⟨w, hw, hz⟩)
    (fun z => F.presheaf.map (homOfLE (inf_le_left.trans inf_le_left) : B z ⟶ O z).op (s z))
    (fun z w => TopCat.Presheaf.section_ext F _ _ _ fun x hx => by
      by_cases e : z = w
      · subst e
        rfl
      · exact (Set.disjoint_left.1 (hd z.2 w.2 fun h => e (Subtype.ext h)) hx.1.1.2
          hx.2.1.2).elim)
  refine ⟨W, hW, hy, t, fun z hz h => ?_⟩
  have hB : z ∈ B ⟨z, h⟩ := ⟨⟨hO z, (hN z).1⟩, hz⟩
  rw [← TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE inf_le_right : B ⟨z, h⟩ ⟶ _) z hB t]
  refine (congrArg _ (ht ⟨z, h⟩)).trans ((TopCat.Presheaf.germ_res_apply _ _ _ _ _).trans (hs z))

include hq in
/-- **Direct images along finite maps are exact.** -/
theorem preservesEpimorphisms_pushforward [T2Space Z] (hf : ∀ y, (q ⁻¹' {y}).Finite) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} k) q).PreservesEpimorphisms := by
  refine ⟨fun {A B} f hf' => ?_⟩
  suffices ∀ y, Epi ((moduleStalk k y).map ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) q).map f))
    from epi_of_stalk_epi _
  intro y
  refine (ModuleCat.epi_iff_surjective _).2 fun b => ?_
  obtain ⟨V, hV, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ b
  have hz (z : Z) (hz : q z ∈ V) : ∃ a, (moduleStalk k z).map f a =
      B.presheaf.germ ((Opens.map q).obj V) z hz t :=
    (ModuleCat.epi_iff_surjective ((moduleStalk k z).map f)).1 inferInstance _
  choose a ha using hz
  classical
  obtain ⟨W, hW, hy, s, hs⟩ := exists_section_of_germs hq (hf y)
    (fun z => if h : q z ∈ V then a z h else 0) hV
  have hst : ∀ z (hz : q z ∈ W), q z = y →
      B.presheaf.germ ((Opens.map q).obj W) z hz (f.hom.app _ s) =
        B.presheaf.germ ((Opens.map q).obj W) z hz
          (B.presheaf.map ((Opens.map q).map (homOfLE hW)).op t) := fun z hz h => by
    refine (TopCat.Presheaf.stalkFunctor_map_germ_apply _ z hz f.hom s).symm.trans ?_
    refine (congrArg _ ((hs z hz h).trans (dif_pos (hW hz)))).trans ((ha z (hW hz)).trans ?_)
    exact (TopCat.Presheaf.germ_res_apply B.presheaf ((Opens.map q).map (homOfLE hW)) z hz t).symm
  obtain ⟨W', i, hy', e⟩ := exists_res_eq_of_germ_eq hq hy _ _ hst
  refine ⟨((TopCat.Sheaf.pushforward (ModuleCat.{0} k) q).obj A).presheaf.germ W y hy s, ?_⟩
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply W y hy
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) q).map f).hom s).trans ?_
  refine TopCat.Presheaf.germ_ext ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) q).obj B).presheaf
    W' hy' i (i ≫ homOfLE hW) (e.trans ?_)
  exact (ConcreteCategory.congr_hom (B.presheaf.map_comp _ _) t).symm

include hq in
/-- **Base change for finite maps**: the germs at `y` of a direct image along `q'` are those at
`g y` of the direct image along `q`, if `g'` maps the fibre of `q'` bijectively onto that of `q` and
is an isomorphism on the germs there. -/
theorem isIso_stalkTranspose_of_fibre [T2Space Z] {Z' Y' : TopCat.{0}} {q' : Z' ⟶ Y'}
    (hq' : IsClosedMap q') {g : Y' ⟶ Y} {g' : Z' ⟶ Z} (w : ∀ z, g (q' z) = q (g' z))
    {F : Z.Sheaf (ModuleCat.{0} k)} {F' : Z'.Sheaf (ModuleCat.{0} k)}
    (b : (TopCat.Sheaf.pushforward _ q).obj F ⟶
      (TopCat.Sheaf.pushforward _ g).obj ((TopCat.Sheaf.pushforward _ q').obj F'))
    {φ : ∀ z, F.presheaf.stalk (g' z) ⟶ F'.presheaf.stalk z} (hφ : ∀ z, IsIso (φ z))
    (hb : ∀ (V : Opens Y) (s : F.presheaf.obj (op ((Opens.map q).obj V))) (z : Z')
      (hz : g (q' z) ∈ V), F'.presheaf.germ ((Opens.map q').obj ((Opens.map g).obj V)) z hz
        (b.hom.app (op V) s) = φ z (F.presheaf.germ ((Opens.map q).obj V) (g' z)
          (show q (g' z) ∈ V from w z ▸ hz) s))
    {y : Y'} (hf : (q ⁻¹' {g y}).Finite) (h₁ : ∀ z, q z = g y → ∃ z', q' z' = y ∧ g' z' = z)
    (h₂ : ∀ z z', q' z = y → q' z' = y → g' z = g' z' → z = z') :
    IsIso (stalkTranspose g b.hom y) := by
  let K := (TopCat.Sheaf.pushforward (ModuleCat.{0} k) q).obj F
  let K' := (TopCat.Sheaf.pushforward (ModuleCat.{0} k) q').obj F'
  have hK {V : Opens Y} (hV : g y ∈ V) (s : F.presheaf.obj (op ((Opens.map q).obj V))) :
      stalkTranspose g b.hom y (K.presheaf.germ V (g y) hV s) =
        K'.presheaf.germ ((Opens.map g).obj V) y hV (b.hom.app (op V) s) :=
    ConcreteCategory.congr_hom (germ_stalkTranspose b.hom y V hV) s
  refine (ConcreteCategory.isIso_iff_bijective _).2
    ⟨(injective_iff_map_eq_zero (stalkTranspose g b.hom y).hom).2 fun a ha => ?_, fun c => ?_⟩
  · obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ a
    obtain ⟨N, hN, i, j, e⟩ := TopCat.Presheaf.germ_eq K'.presheaf y (U := (Opens.map g).obj V)
      (V := (Opens.map g).obj V) hV hV (b.hom.app (op V) s) 0
        ((hK hV s).symm.trans (ha.trans (map_zero (K'.presheaf.germ _ y _).hom).symm))
    obtain ⟨W, j, hW, e⟩ := exists_res_eq_of_germ_eq hq hV s 0 fun z hz h => by
      obtain ⟨z', hy, rfl⟩ := h₁ z h
      have hV' : g (q' z') ∈ V := w z' ▸ hz
      have e' : F'.presheaf.germ ((Opens.map q').obj ((Opens.map g).obj V)) z' hV'
          (b.hom.app (op V) s) = F'.presheaf.germ _ z' hV' 0 :=
        TopCat.Presheaf.germ_ext F'.presheaf ((Opens.map q').obj N)
          (show q' z' ∈ N from hy ▸ hN) ((Opens.map q').map i) ((Opens.map q').map j) e
      refine ((ConcreteCategory.isIso_iff_bijective (φ z')).1 (hφ z')).1
        ((hb V s z' hV').symm.trans (e'.trans ?_))
      exact (map_zero (F'.presheaf.germ _ z' hV').hom).trans ((map_zero (φ z').hom).symm.trans
        (congrArg (φ z') (map_zero (F.presheaf.germ ((Opens.map q).obj V) (g' z') hz).hom).symm))
    refine (TopCat.Presheaf.germ_ext K.presheaf W hW j j e).trans
      (map_zero (K.presheaf.germ V (g y) hV).hom)
  · obtain ⟨N, hN, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ c
    have ha : ∀ z, ∃ a : F.presheaf.stalk z, ∀ z' (hz : q' z' = y) (e : z = g' z'),
        φ z' (e ▸ a) =
          F'.presheaf.germ ((Opens.map q').obj N) z' (show q' z' ∈ N from hz ▸ hN) t := by
      intro z
      by_cases h : ∃ z', q' z' = y ∧ g' z' = z
      · obtain ⟨z', hy, rfl⟩ := h
        obtain ⟨a, ha⟩ := ((ConcreteCategory.isIso_iff_bijective (φ z')).1 (hφ z')).2
          (F'.presheaf.germ ((Opens.map q').obj N) z' (show q' z' ∈ N from hy ▸ hN) t)
        refine ⟨a, fun z'' hz e => ?_⟩
        obtain rfl := h₂ z' z'' hy hz e
        exact ha
      · exact ⟨0, fun z' hz e => (h ⟨z', hz, e.symm⟩).elim⟩
    choose a ha using ha
    obtain ⟨W, -, hW, s, hs⟩ := exists_section_of_germs hq hf a (V := ⊤) trivial
    refine ⟨K.presheaf.germ W (g y) hW s, (hK hW s).trans ?_⟩
    let M : Opens Y' := (Opens.map g).obj W ⊓ N
    let i : M ⟶ (Opens.map g).obj W := homOfLE inf_le_left
    let j : M ⟶ N := homOfLE inf_le_right
    obtain ⟨M', l, hM', e⟩ := exists_res_eq_of_germ_eq hq' (V := M) ⟨hW, hN⟩
      (F'.presheaf.map ((Opens.map q').map i).op (b.hom.app (op W) s))
      (F'.presheaf.map ((Opens.map q').map j).op t) fun z hz h => by
        refine (TopCat.Presheaf.germ_res_apply F'.presheaf _ z hz _).trans (Eq.trans ?_
          (TopCat.Presheaf.germ_res_apply F'.presheaf _ z hz _).symm)
        exact (hb W s z hz.1).trans ((congrArg (φ z) (hs _ (w z ▸ hz.1)
          ((w z).symm.trans (congrArg g h)))).trans (ha _ z h rfl))
    refine TopCat.Presheaf.germ_ext K'.presheaf M' hM' (l ≫ i) (l ≫ j) ?_
    refine (ConcreteCategory.congr_hom (F'.presheaf.map_comp _ _) _).trans (e.trans ?_)
    exact (ConcreteCategory.congr_hom (F'.presheaf.map_comp _ _) _).symm

end FiniteDirectImage

/-!
### Vanishing cycles and direct images along finite maps

Let `G : U' → U` be a closed map with finite fibres and `f` a function on `U`.  Where the fibres of
`G` are single points, the vanishing cycles of `f ∘ G` with coefficients in a complex are those of
`f` with coefficients in its direct image.

#### Main results

* `FurtherNotions.ChartMonodromy.quasiIso_vanishingCyclesMap_id`
-/

section FiniteVanishing

open CategoryTheory Limits TopologicalSpace Opposite Topology TopCat.Sheaf.Microlocal
  FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {k : Type} [CommRing k] {U U' : TopCat.{0}} {G : U' ⟶ U} (hG : IsClosedMap G)

section Cover

variable {f : U → ℂ} {f' : U' → ℂ} (hf : ∀ u, f' u = f (G u))

include hG in
/-- The map of covers over a finite map is closed. -/
theorem isClosedMap_expCoverMap (hG' : ∀ u, (G ⁻¹' {u}).Finite) :
    IsClosedMap (expCoverMap (exp_coverLog hf) : expCover f' ⟶ expCover f) := by
  have hp : IsProperMap G := isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨G.hom.continuous, hG, fun u => (hG' u).isCompact⟩
  have hp' : IsClosedMap (Prod.map G (id : ℂ → ℂ)) := (hp.prodMap isProperMap_id).isClosedMap
  intro S hS
  obtain ⟨T, hT, rfl⟩ := isClosed_induced_iff.1 hS
  refine isClosed_induced_iff.2 ⟨_, hp' T hT, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨u, l⟩, hu, e⟩
    have e' : (G u, l) = y.1 := e
    refine ⟨⟨(u, l), ?_⟩, hu, Subtype.ext e'⟩
    have := y.2
    rw [← e'] at this
    exact this.trans (hf u).symm
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.1, hx, rfl⟩

/-- The fibres of the map of covers are finite. -/
theorem finite_fibre_expCoverMap (hG' : ∀ u, (G ⁻¹' {u}).Finite) (y : expCover f) :
    ((expCoverMap (exp_coverLog hf) : expCover f' ⟶ expCover f) ⁻¹' {y}).Finite :=
  Set.Finite.of_injOn (f := fun x : expCover f' => x.1.1) (t := G ⁻¹' {y.1.1})
    (fun _ hx => congrArg (fun y : expCover f => y.1.1) hx)
    (fun _ hx _ hx' e => Subtype.ext (Prod.ext e ((congrArg (fun y : expCover f => y.1.2) hx).trans
      (congrArg (fun y : expCover f => y.1.2) hx').symm))) (hG' _)

end Cover

section Stalk

variable {F : U'.Sheaf (ModuleCat.{0} k)}

include hG in
/-- The germs of a direct image at a point with one point over it. -/
theorem isIso_stalkTranspose_id [T2Space U'] (u : U') (hu : ∀ v, G v = G u → v = u) :
    IsIso (stalkTranspose G (𝟙 _ : (TopCat.Sheaf.pushforward (ModuleCat.{0} k) G).obj F ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{0} k) G).obj F).hom u) := by
  have := isIso_stalkTranspose_of_fibre (q' := 𝟙 U') (g := G) (g' := 𝟙 U') hG IsClosedMap.id
    (fun _ => rfl) (F := F) (F' := F) (𝟙 _) (φ := fun _ => 𝟙 _) (fun _ => IsIso.id _)
    (fun _ _ _ _ => rfl) (y := u) ((Set.finite_singleton u).subset hu)
    (fun z hz => ⟨u, rfl, (hu z hz).symm⟩) (fun _ _ h h' _ => h.trans h'.symm)
  exact this

include hG in
/-- The counit is an isomorphism on the germs at a point which is alone in its fibre. -/
theorem isIso_stalk_counit [T2Space U'] (u : U') (hu : ∀ v, G v = G u → v = u) :
    IsIso ((moduleStalk k u).map
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) G).counit.app F)) := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) G
  have e : pullbackStalkHom G _ u ≫ (moduleStalk k u).map (adj.counit.app F) =
      stalkTranspose G (𝟙 _ : (TopCat.Sheaf.pushforward (ModuleCat.{0} k) G).obj F ⟶
        (TopCat.Sheaf.pushforward (ModuleCat.{0} k) G).obj F).hom u :=
    (stalkTranspose_comp _ _ u).symm.trans (congrArg (fun b => stalkTranspose G b u)
      (congrArg (·.hom) (adj.right_triangle_components F)))
  have h₁ := isIso_pullbackStalkHom G ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) G).obj F) u
  have h₂ := e.symm ▸ isIso_stalkTranspose_id hG u hu
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ (pullbackStalkHom G _ u) _ h₁ h₂

/-- The inverse image of a map which is an isomorphism on germs is an isomorphism. -/
theorem isIso_pullback_map {P : TopCat.{0}} (i : P ⟶ U) {A B : U.Sheaf (ModuleCat.{0} k)}
    (a : A ⟶ B) (h : ∀ x, IsIso ((moduleStalk k (i x)).map a)) :
    IsIso ((TopCat.Sheaf.pullback (ModuleCat.{0} k) i).map a) := by
  refine isIso_of_moduleStalk _ fun x => ?_
  have h₁ := isIso_pullbackStalkHom i A x
  have h₂ := isIso_pullbackStalkHom i B x
  refine @IsIso.of_isIso_comp_left _ _ _ _ _ (pullbackStalkHom i A x) _ h₁ ?_
  rw [pullbackStalkHom_naturality]
  exact IsIso.comp_isIso' (h x) h₂

end Stalk

section BaseChange

variable {f : U → ℂ} {f' : U' → ℂ} (hf : ∀ u, f' u = f (G u)) (hG' : ∀ u, (G ⁻¹' {u}).Finite)

include hG hG' in
/-- Direct images along a finite map commute with inverse images along the projection of the cover
by logarithms. -/
theorem isIso_adjunct_map_unit [T2Space U'] (F : U'.Sheaf (ModuleCat.{0} k)) :
    IsIso (((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k)
      (expProjection f)).homEquiv ((TopCat.Sheaf.pushforward _ G).obj F)
        ((TopCat.Sheaf.pushforward _ (expCoverMap (exp_coverLog hf))).obj
          ((TopCat.Sheaf.pullback _ (expProjection f')).obj F))).symm
        ((TopCat.Sheaf.pushforward _ G).map ((TopCat.Sheaf.pullbackPushforwardAdjunction
          (ModuleCat.{0} k) (expProjection f')).unit.app F))) := by
  refine isIso_adjunct_of_stalkTranspose _ fun y => ?_
  refine isIso_stalkTranspose_of_fibre (q' := expCoverMap (exp_coverLog hf))
    (g' := expProjection f') hG (isClosedMap_expCoverMap hG hf hG') (fun _ => rfl) _
    (φ := fun z => pullbackStalkHom (expProjection f') F z) (fun z => isIso_pullbackStalkHom _ F z)
    (fun V s z hz => ?_) (hG' _) (fun z hz => ?_) fun z z' h h' e => ?_
  · exact (ConcreteCategory.congr_hom (germ_stalkTranspose (g := expProjection f')
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) _).unit.app F).hom z
        ((Opens.map G).obj V) hz) s).symm
  · exact ⟨⟨(z, y.1.2), y.2.trans ((congrArg f hz.symm).trans (hf z).symm)⟩,
      Subtype.ext (Prod.ext hz rfl), rfl⟩
  · exact Subtype.ext (Prod.ext e (congrArg (fun y : expCover f => y.1.2) (h.trans h'.symm)))

include hG hG' in
/-- The extension of the identity of a direct image to the resolutions on the covers is a
quasi-isomorphism. -/
theorem quasiIso_of_extension [T2Space U'] {D : SheafComplex k U'}
    {e : (resolution k _).obj ((inverseImageFunctor k (expProjection f)).obj
        ((directImageFunctor k G).obj D)) ⟶
      (directImageFunctor k (expCoverMap (exp_coverLog hf))).obj
        ((resolution k _).obj ((inverseImageFunctor k (expProjection f')).obj D))}
    (he : (toCoverDirectImage k f).app _ ≫ (directImageFunctor k (expProjection f)).map e =
      𝟙 _ ≫ (directImageFunctor k G).map ((toCoverDirectImage k f').app D)) : QuasiIso e := by
  let a := imageAdjunction k (expProjection f)
  let a' := imageAdjunction k (expProjection f')
  let B := directImageFunctor k (expCoverMap (exp_coverLog hf))
  let r' := (toResolution k _).app ((inverseImageFunctor k (expProjection f')).obj D)
  let β : (inverseImageFunctor k (expProjection f)).obj ((directImageFunctor k G).obj D) ⟶
      B.obj ((inverseImageFunctor k (expProjection f')).obj D) :=
    (a.homEquiv _ _).symm ((directImageFunctor k G).map (a'.unit.app D))
  have hβ : IsIso β := by
    have (n : ℤ) : IsIso (β.f n) := isIso_adjunct_map_unit hG hf hG' (D.X n)
    exact HomologicalComplex.Hom.isIso_of_components β
  have h : (toResolution k _).app _ ≫ e = β ≫ B.map r' := by
    refine (a.homEquiv _ (B.obj _)).injective ?_
    refine (a.homEquiv_unit _ _ _).trans ((congrArg (a.unit.app _ ≫ ·)
      ((directImageFunctor k (expProjection f)).map_comp _ _)).trans
        ((Category.assoc _ _ _).symm.trans (he.trans (Category.id_comp _)))) |>.trans ?_
    refine Eq.trans ?_ (a.homEquiv_naturality_right β (B.map r')).symm
    refine ((directImageFunctor k G).map_comp _ _).trans (congrArg (· ≫ _) ?_)
    exact ((a.homEquiv ((directImageFunctor k G).obj D)
      (B.obj ((inverseImageFunctor k (expProjection f')).obj D))).apply_symm_apply _).symm
  have : T2Space (expCover f') :=
    inferInstanceAs (T2Space {p : U' × ℂ // Complex.exp p.2 = f' p.1})
  have := preservesEpimorphisms_pushforward (k := k) (isClosedMap_expCoverMap hG hf hG')
    (finite_fibre_expCoverMap hf hG')
  have := Functor.preservesHomology_of_preservesEpis_and_kernels
    (TopCat.Sheaf.pushforward (ModuleCat.{0} k) (expCoverMap (exp_coverLog hf)))
  have : QuasiIso r' := (resolution_spec k _).2.1
  have : QuasiIso (B.map r') := inferInstance
  have : QuasiIso ((toResolution k _).app _ ≫ e) := h ▸ inferInstance
  have := (resolution_spec k ((inverseImageFunctor k (expProjection f)).obj
    ((directImageFunctor k G).obj D))).2.1
  exact quasiIso_of_comp_left ((toResolution k _).app _) e

end BaseChange

section Cone

variable {P P' : TopCat.{0}} {i : P ⟶ U} {i' : P' ⟶ U'} {j : P' ⟶ P} (h : j ≫ i = i' ≫ G)
  (hP : ∀ x v, G v = G (i' x) → v = i' x)

include hG hP in
/-- At points which are alone in their fibres the inverse image of a direct image is the inverse
image. -/
theorem isIso_restrictHom_id [T2Space U'] (D : SheafComplex k U') :
    IsIso (restrictHom k h (𝟙 ((directImageFunctor k G).obj D))) := by
  have (n : ℤ) :
      IsIso (((inverseImageFunctor k i').map ((imageAdjunction k G).counit.app D)).f n) :=
    isIso_pullback_map i' _ fun x => isIso_stalk_counit hG (i' x) (hP x)
  have := HomologicalComplex.Hom.isIso_of_components
    ((inverseImageFunctor k i').map ((imageAdjunction k G).counit.app D))
  rw [restrictHom, Adjunction.homEquiv_symm_id]
  exact IsIso.comp_isIso' ((pullbackSquareIso k h).app _).isIso_hom this

/-- A map of cones given by two quasi-isomorphisms of inverse images is a quasi-isomorphism. -/
theorem quasiIso_restrictCone_of_restrictHom {A B : SheafComplex k U} {a : A ⟶ B}
    {A' B' : SheafComplex k U'} {a' : A' ⟶ B'} (s : A ⟶ (directImageFunctor k G).obj A')
    (t : B ⟶ (directImageFunctor k G).obj B') (w : a ≫ t = s ≫ (directImageFunctor k G).map a')
    (hs : QuasiIso (restrictHom k h s)) (ht : QuasiIso (restrictHom k h t)) :
    QuasiIso (restrictCone h s t w) := by
  have h₁ := @DerivedCategory.quasiIso_mappingCone_map _ _ _ _ _ _ _
    ((inverseImageFunctor k j).map ((inverseImageFunctor k i).map a))
    ((inverseImageFunctor k i').map a') (restrictHom k h s) (restrictHom k h t)
    ((map_comp_restrictHom h a t).trans ((congrArg _ w).trans (restrictHom_comp_map h s a').symm))
    hs ht
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
    (CochainComplex.mappingCone.mapHomologicalComplexIso ((inverseImageFunctor k i).map a)
      (TopCat.Sheaf.pullback (ModuleCat.{0} k) j)) (Iso.refl _) (Category.comp_id _).symm)).2 h₁

include hG hP in
/-- **Vanishing cycles commute with direct images along finite maps** at the points which are alone
in their fibres. -/
theorem quasiIso_vanishingCyclesMap_id [T2Space U'] {f : U → ℂ} {f' : U' → ℂ}
    (hf : ∀ u, f' u = f (G u)) (hG' : ∀ u, (G ⁻¹' {u}).Finite) (D : SheafComplex k U') :
    QuasiIso (vanishingCyclesMap k h (exp_coverLog hf) (𝟙 ((directImageFunctor k G).obj D))) := by
  let w := exists_resolution_map k (exp_coverLog hf) (𝟙 ((directImageFunctor k G).obj D))
  have he := quasiIso_of_extension hG hf hG' w.choose_spec
  obtain ⟨-, _, _, -⟩ := resolution_spec k ((inverseImageFunctor k (expProjection f)).obj
    ((directImageFunctor k G).obj D))
  obtain ⟨-, _, _, -⟩ := resolution_spec k ((inverseImageFunctor k (expProjection f')).obj D)
  have := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k)
    (expCoverMap (exp_coverLog hf))).isKInjective_mapHomologicalComplex_obj
      ((resolution k _).obj ((inverseImageFunctor k (expProjection f')).obj D))
  have hr (E : SheafComplex k U') :
      QuasiIso (restrictHom k h (𝟙 ((directImageFunctor k G).obj E))) :=
    have := isIso_restrictHom_id hG h hP E
    inferInstance
  have hi {X Y : TopCat.{0}} (x : X ⟶ Y) {A B : SheafComplex k Y} (a : A ⟶ B) (ha : QuasiIso a) :
      QuasiIso ((inverseImageFunctor k x).map a) := inferInstance
  let E := (directImageFunctor k (expProjection f')).obj
    ((resolution k _).obj ((inverseImageFunctor k (expProjection f')).obj D))
  have e := map_comp_restrictHom h ((directImageFunctor k (expProjection f)).map w.choose)
    (𝟙 ((directImageFunctor k G).obj E))
  refine quasiIso_restrictCone_of_restrictHom h _ _ _ (hr D)
    ((e.trans (congrArg (restrictHom k h) (Category.comp_id _))) ▸ quasiIso_comp
      (hφ := hi j _ (hi i _ (quasiIso_directImage_map (expProjection f) w.choose)))
        (hφ' := hr E) ..)

end Cone

end FiniteVanishing

end FurtherNotions.ChartMonodromy

end
