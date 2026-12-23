import Canon.Lemmas.InfinityCat.LeftAnodyne
import Canon.Lemmas.SSet.OverPresentable
import Mathlib.CategoryTheory.SmallObject.Basic

/-!
# Reflection of left fibrations onto the ones local for a set of maps

Let `e i : A i ⟶ B i` be a small family of maps over a simplicial set `S`. A left fibration over
`S` is local for the family when restriction along every `e i` is a trivial fibration on mapping
spaces over `S`. Every simplicial set over `S` maps to a local left fibration, and restriction
along this map is a trivial fibration on the maps into any local left fibration. This is the
existence of sheafification of presheaves of spaces, in the model by left fibrations.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
  MorphismProperty

noncomputable section

namespace InfinityCat.LeftLocalization

open SSet

variable {S : SSet.{u}} {X Y : Over S}

/-- Restriction of maps over `S` along a map over `S`. -/
abbrev restr (j : X ⟶ Y) (V : Over S) : mapOver Y.hom V.hom ⟶ mapOver X.hom V.hom :=
  mapOver.precomp j.left (Over.w j) V.hom

/-- Restriction along `j` lifts against `a` as soon as the evident extension problems over `S`
have solutions. -/
theorem hasLiftingProperty_restr (j : X ⟶ Y) (V : Over S) {P Q : SSet.{u}} (a : P ⟶ Q)
    (h : ∀ (u : Y.left ⊗ P ⟶ V.left) (v : X.left ⊗ Q ⟶ V.left), u ≫ V.hom = fst _ _ ≫ Y.hom →
      v ≫ V.hom = fst _ _ ≫ X.hom → (j.left ▷ P) ≫ u = (X.left ◁ a) ≫ v →
      ∃ w : Y.left ⊗ Q ⟶ V.left, w ≫ V.hom = fst _ _ ≫ Y.hom ∧ (Y.left ◁ a) ≫ w = u ∧
        (j.left ▷ Q) ≫ w = v) :
    HasLiftingProperty a (restr j V) := by
  refine ⟨fun {top bot} sq => ?_⟩
  have hu : ((Y.left ◁ top) ≫ mapOver.ev Y.hom V.hom) ≫ V.hom = fst _ _ ≫ Y.hom := by
    rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]
  have hv : ((X.left ◁ bot) ≫ mapOver.ev X.hom V.hom) ≫ V.hom = fst _ _ ≫ X.hom := by
    rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]
  obtain ⟨w, hw, hwu, hwv⟩ := h _ _ hu hv (by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← sq.w, MonoidalCategory.whiskerLeft_comp_assoc,
      mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc])
  refine ⟨⟨⟨mapOver.curry Y.hom V.hom w hw, ?_, ?_⟩⟩⟩
  · apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev, hwu]
  · apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, hwv]

/-- Extension problems over `S` have solutions when restriction lifts. -/
theorem exists_extension {j : X ⟶ Y} {V : Over S} {P Q : SSet.{u}} {a : P ⟶ Q}
    (h : HasLiftingProperty a (restr j V)) (u : Y.left ⊗ P ⟶ V.left) (v : X.left ⊗ Q ⟶ V.left)
    (hu : u ≫ V.hom = fst _ _ ≫ Y.hom) (hv : v ≫ V.hom = fst _ _ ≫ X.hom)
    (huv : (j.left ▷ P) ≫ u = (X.left ◁ a) ≫ v) :
    ∃ w : Y.left ⊗ Q ⟶ V.left, w ≫ V.hom = fst _ _ ≫ Y.hom ∧ (Y.left ◁ a) ≫ w = u ∧
      (j.left ▷ Q) ≫ w = v := by
  have sq : CommSq (mapOver.curry Y.hom V.hom u hu) a (restr j V)
      (mapOver.curry X.hom V.hom v hv) := ⟨by
    apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, huv,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev]⟩
  refine ⟨(Y.left ◁ sq.lift) ≫ mapOver.ev Y.hom V.hom, ?_, ?_, ?_⟩
  · rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, sq.fac_left, mapOver.whiskerLeft_curry_ev]
  · rw [← whisker_exchange_assoc, ← mapOver.whiskerLeft_precomp_ev j.left (Over.w j),
      ← MonoidalCategory.whiskerLeft_comp_assoc, sq.fac_right, mapOver.whiskerLeft_curry_ev]

/-- Restriction along `j` is a trivial fibration on maps into `V`. -/
def Restricts (j : X ⟶ Y) (V : Over S) : Prop :=
  (MorphismProperty.monomorphisms SSet.{u}).rlp (restr j V)

/-- It suffices to lift against boundary inclusions. -/
theorem restricts_of_boundary {j : X ⟶ Y} {V : Over S}
    (h : ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (restr j V)) :
    Restricts j V := by
  rw [Restricts, SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact h n

variable {ι : Type u} {A B : ι → Over S} (e : ∀ i, A i ⟶ B i)

/-- A left fibration over `S` is local for a family of maps over `S` when restriction along
each of them is a trivial fibration on mapping spaces. -/
structure IsLocal (V : Over S) : Prop where
  /-- it is a left fibration -/
  leftFibration : leftFibrations V.hom
  /-- restriction along each map of the family is a trivial fibration -/
  restricts : ∀ i, Restricts (e i) V

/-- The pushout-product of a map of the family with a boundary inclusion. -/
abbrev cellSq (i : ι) (n : ℕ) :=
  Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) (e i).left
    (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι

/-- The target of a cell: `B i` times a simplex. -/
abbrev cellTarget (i : ι) (n : ℕ) : Over S :=
  Over.mk (fst (B i).left Δ[n] ≫ (B i).hom)

/-- The source of a cell. -/
abbrev cellSource (i : ι) (n : ℕ) : Over S :=
  Over.mk ((cellSq e i n).ι ≫ (cellTarget (B := B) i n).hom)

/-- A cell. -/
abbrev cell (i : ι) (n : ℕ) : cellSource e i n ⟶ cellTarget (B := B) i n :=
  Over.homMk (cellSq e i n).ι rfl

/-- The indices of the generating maps: horns over `S` and cells. -/
abbrev GenIndex (S : SSet.{u}) (ι : Type u) : Type u :=
  (Σ n : ℕ, Fin (n + 1) × ((Δ[n + 1] : SSet.{u}) ⟶ S)) ⊕ (ι × ℕ)

/-- The source of a generating map. -/
abbrev genSource : GenIndex S ι → Over S
  | .inl ⟨n, k, b⟩ => Over.mk ((Λ[n + 1, k.castSucc]).ι ≫ b)
  | .inr (i, n) => cellSource e i n

/-- The target of a generating map. -/
abbrev genTarget : GenIndex S ι → Over S
  | .inl ⟨_, _, b⟩ => Over.mk b
  | .inr (i, n) => cellTarget (B := B) i n

/-- The generating maps. -/
abbrev gen : ∀ g : GenIndex S ι, genSource e g ⟶ genTarget (B := B) g
  | .inl ⟨_, _, _⟩ => Over.homMk _ rfl
  | .inr (i, n) => cell e i n

/-- A map with the lifting property against the generating maps and the target `S` is local. -/
theorem isLocal_of_rlp {W : Over S}
    (h : (MorphismProperty.ofHoms (gen e)).rlp (Over.mkIdTerminal.from W)) : IsLocal e W := by
  constructor
  · rintro _ _ _ ⟨k, hk⟩
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hk)
    refine ⟨fun {top bot} sq => ?_⟩
    have := h _ ⟨Sum.inl ⟨_, k, bot⟩⟩
    have sq' : CommSq (Over.homMk top sq.w : genSource e (.inl ⟨_, k, bot⟩) ⟶ W)
        (gen e (.inl ⟨_, k, bot⟩)) (Over.mkIdTerminal.from W)
        (Over.mkIdTerminal.from _) := ⟨Over.mkIdTerminal.hom_ext _ _⟩
    exact ⟨⟨⟨sq'.lift.left, congrArg CommaMorphism.left sq'.fac_left, Over.w sq'.lift⟩⟩⟩
  · refine fun i => restricts_of_boundary fun n => hasLiftingProperty_restr _ _ _
      fun u v hu hv huv => ?_
    let sq := cellSq e i n
    let t : sq.pt ⟶ W.left := sq.isPushout.desc u v huv
    have hl : sq.inl ≫ t = u := sq.isPushout.inl_desc _ _ _
    have hr : sq.inr ≫ t = v := sq.isPushout.inr_desc _ _ _
    have ht : t ≫ W.hom = (cellSource e i n).hom := by
      apply sq.hom_ext
      · rw [reassoc_of% hl, hu]
        change _ = sq.inl ≫ sq.ι ≫ fst _ _ ≫ (B i).hom
        rw [sq.inl_ι_assoc]
        exact (whiskerLeft_fst_assoc _ _ _).symm
      · rw [reassoc_of% hr, hv]
        change _ = sq.inr ≫ sq.ι ≫ fst _ _ ≫ (B i).hom
        rw [sq.inr_ι_assoc]
        exact ((whiskerRight_fst_assoc _ _ _).trans (by rw [Over.w (e i)])).symm
    have := h _ ⟨Sum.inr (i, n)⟩
    have sq' : CommSq (Over.homMk t ht : genSource e (.inr (i, n)) ⟶ W)
        (gen e (.inr (i, n))) (Over.mkIdTerminal.from W)
        (Over.mkIdTerminal.from _) := ⟨Over.mkIdTerminal.hom_ext _ _⟩
    have hw : sq.ι ≫ sq'.lift.left = t := congrArg CommaMorphism.left sq'.fac_left
    refine ⟨sq'.lift.left, Over.w sq'.lift, ?_, ?_⟩
    · exact ((sq.inl_ι_assoc _).symm.trans (congrArg (sq.inl ≫ ·) hw)).trans hl
    · exact ((sq.inr_ι_assoc _).symm.trans (congrArg (sq.inr ≫ ·) hw)).trans hr

/-- Restriction along a left anodyne map over `S` is a trivial fibration on maps into a left
fibration. -/
theorem restricts_of_leftAnodyne (j : X ⟶ Y) (hj : leftAnodyne j.left) {V : Over S}
    (hV : leftFibrations V.hom) : Restricts j V := by
  intro P Q a ha
  have : Mono a := ha
  refine hasLiftingProperty_restr _ _ _ fun u v hu hv huv => ?_
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j.left a
  have := leftAnodyne_pushoutObjObjι' sq hj _ hV
  let t : sq.pt ⟶ V.left := sq.isPushout.desc u v huv
  have hl : sq.inl ≫ t = u := sq.isPushout.inl_desc _ _ _
  have hr : sq.inr ≫ t = v := sq.isPushout.inr_desc _ _ _
  have c : CommSq t sq.ι V.hom (fst _ _ ≫ Y.hom) := ⟨by
    apply sq.hom_ext
    · rw [reassoc_of% hl, hu, sq.inl_ι_assoc]
      exact (whiskerLeft_fst_assoc _ _ _).symm
    · rw [reassoc_of% hr, hv, sq.inr_ι_assoc]
      exact ((whiskerRight_fst_assoc _ _ _).trans (by rw [Over.w j])).symm⟩
  refine ⟨c.lift, c.fac_right, ?_, ?_⟩
  · exact ((sq.inl_ι_assoc _).symm.trans (congrArg (sq.inl ≫ ·) c.fac_left)).trans hl
  · exact ((sq.inr_ι_assoc _).symm.trans (congrArg (sq.inr ≫ ·) c.fac_left)).trans hr

/-- Restriction along a cell is a trivial fibration on maps into a local object. -/
theorem restricts_cell {V : Over S} (hV : IsLocal e V) (i : ι) (n : ℕ) :
    Restricts (cell e i n) V := by
  refine restricts_of_boundary fun m => hasLiftingProperty_restr _ _ _ fun u₀ v₀ hu₀ hv₀ huv₀ => ?_
  let sq := cellSq e i n
  let u : ((B i).left ⊗ Δ[n]) ⊗ (∂Δ[m] : SSet.{u}) ⟶ V.left := u₀
  let v : sq.pt ⊗ Δ[m] ⟶ V.left := v₀
  have hu : u ≫ V.hom = fst _ _ ≫ fst _ _ ≫ (B i).hom := hu₀
  have hv : v ≫ V.hom = fst _ _ ≫ sq.ι ≫ fst _ _ ≫ (B i).hom := hv₀
  have huv : (sq.ι ▷ _) ≫ u = (sq.pt ◁ ∂Δ[m].ι) ≫ v := huv₀
  let sn : (∂Δ[n] : SSet.{u}) ⟶ Δ[n] := ∂Δ[n].ι
  let sm : (∂Δ[m] : SSet.{u}) ⟶ Δ[m] := ∂Δ[m].ι
  let K : (Δ[n] ⊗ Δ[m] : SSet.{u}).Subcomplex := Subcomplex.unionProd ∂Δ[n] ∂Δ[m]
  let i₁ : Δ[n] ⊗ (∂Δ[m] : SSet.{u}) ⟶ (K : SSet.{u}) := Subcomplex.unionProd.ι₁ _ _
  let i₂ : (∂Δ[n] : SSet.{u}) ⊗ Δ[m] ⟶ (K : SSet.{u}) := Subcomplex.unionProd.ι₂ _ _
  have hi₁ : i₁ ≫ K.ι = Δ[n] ◁ sm := Subcomplex.unionProd.ι₁_ι _ _
  have hi₂ : i₂ ≫ K.ι = sn ▷ Δ[m] := Subcomplex.unionProd.ι₂_ι _ _
  have hK (Z : SSet.{u}) := (Subcomplex.unionProd.isPushout
    (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex)).map
      (tensorLeft Z)
  let cB : (B i).left ⊗ (Δ[n] ⊗ (∂Δ[m] : SSet.{u})) ⟶ V.left := (α_ _ _ _).inv ≫ u
  let cR : (B i).left ⊗ ((∂Δ[n] : SSet.{u}) ⊗ Δ[m]) ⟶ V.left :=
    (α_ _ _ _).inv ≫ (sq.inl ▷ Δ[m]) ≫ v
  have hc : ((B i).left ◁ (sn ▷ (∂Δ[m] : SSet.{u}))) ≫ cB =
      ((B i).left ◁ ((∂Δ[n] : SSet.{u}) ◁ sm)) ≫ cR := by
    change _ ≫ _ ≫ u = _ ≫ _ ≫ _ ≫ v
    rw [associator_inv_naturality_middle_assoc, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc]
    refine congrArg ((α_ _ _ _).inv ≫ ·) ?_
    have h₁ : (((B i).left ◁ sn) ▷ (∂Δ[m] : SSet.{u})) =
        (sq.inl ▷ _) ≫ (sq.ι ▷ _) := by
      rw [← comp_whiskerRight, sq.inl_ι]; rfl
    rw [h₁, Category.assoc]
    exact congrArg ((sq.inl ▷ _) ≫ ·) huv
  let u' : (B i).left ⊗ (K : SSet.{u}) ⟶ V.left := (hK (B i).left).desc cB cR hc
  have hu₁ : ((B i).left ◁ i₁) ≫ u' = cB := (hK (B i).left).inl_desc _ _ _
  have hu₂ : ((B i).left ◁ i₂) ≫ u' = cR := (hK (B i).left).inr_desc _ _ _
  let v' : (A i).left ⊗ (Δ[n] ⊗ Δ[m]) ⟶ V.left := (α_ _ _ _).inv ≫ (sq.inr ▷ Δ[m]) ≫ v
  have hu' : u' ≫ V.hom = fst _ _ ≫ (B i).hom := by
    apply (hK (B i).left).hom_ext
    · change ((B i).left ◁ i₁) ≫ u' ≫ V.hom = ((B i).left ◁ i₁) ≫ fst _ _ ≫ (B i).hom
      rw [reassoc_of% hu₁, whiskerLeft_fst_assoc]
      change ((α_ _ _ _).inv ≫ u) ≫ V.hom = _
      rw [Category.assoc, hu]
      exact (associator_inv_fst_fst_assoc _ _ _ _)
    · change ((B i).left ◁ i₂) ≫ u' ≫ V.hom = ((B i).left ◁ i₂) ≫ fst _ _ ≫ (B i).hom
      rw [reassoc_of% hu₂, whiskerLeft_fst_assoc]
      change ((α_ _ _ _).inv ≫ _ ≫ v) ≫ V.hom = _
      rw [Category.assoc, Category.assoc, hv, whiskerRight_fst_assoc]
      change _ ≫ fst _ _ ≫ sq.inl ≫ sq.ι ≫ fst _ _ ≫ (B i).hom = _
      rw [sq.inl_ι_assoc]
      refine (congrArg (fun t => (α_ _ _ _).inv ≫ fst _ _ ≫ t)
        (whiskerLeft_fst_assoc _ _ _)).trans ?_
      exact (associator_inv_fst_fst_assoc _ _ _ _)
  have hv' : v' ≫ V.hom = fst _ _ ≫ (A i).hom := by
    change ((α_ _ _ _).inv ≫ _ ≫ v) ≫ V.hom = _
    rw [Category.assoc, Category.assoc, hv, whiskerRight_fst_assoc]
    change _ ≫ fst _ _ ≫ sq.inr ≫ sq.ι ≫ fst _ _ ≫ (B i).hom = _
    rw [sq.inr_ι_assoc]
    refine (congrArg (fun t => (α_ _ _ _).inv ≫ fst _ _ ≫ t)
      ((whiskerRight_fst_assoc _ _ _).trans (by rw [Over.w (e i)]))).trans ?_
    exact (associator_inv_fst_fst_assoc _ _ _ _)
  have huv' : ((e i).left ▷ (K : SSet.{u})) ≫ u' = ((A i).left ◁ K.ι) ≫ v' := by
    apply (hK (A i).left).hom_ext
    · change ((A i).left ◁ i₁) ≫ _ ≫ u' = ((A i).left ◁ i₁) ≫ _ ≫ v'
      rw [whisker_exchange_assoc, hu₁, ← MonoidalCategory.whiskerLeft_comp_assoc, hi₁]
      change _ ≫ _ ≫ u = _ ≫ _ ≫ _ ≫ v
      rw [associator_inv_naturality_left_assoc, associator_inv_naturality_right_assoc,
        whisker_exchange_assoc]
      refine congrArg ((α_ _ _ _).inv ≫ ·) ?_
      have h₁ : (((e i).left ▷ Δ[n]) ▷ (∂Δ[m] : SSet.{u})) =
          (sq.inr ▷ _) ≫ (sq.ι ▷ _) := by
        rw [← comp_whiskerRight, sq.inr_ι]; rfl
      rw [h₁, Category.assoc]
      exact congrArg ((sq.inr ▷ _) ≫ ·) huv
    · change ((A i).left ◁ i₂) ≫ _ ≫ u' = ((A i).left ◁ i₂) ≫ _ ≫ v'
      rw [whisker_exchange_assoc, hu₂, ← MonoidalCategory.whiskerLeft_comp_assoc, hi₂]
      change _ ≫ _ ≫ _ ≫ v = _ ≫ _ ≫ _ ≫ v
      rw [associator_inv_naturality_left_assoc, associator_inv_naturality_middle_assoc,
        ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
      refine congrArg (fun t => (α_ _ _ _).inv ≫ (t ▷ Δ[m]) ≫ v) ?_
      exact sq.isPushout.w
  obtain ⟨w, hw, hwu, hwv⟩ := exists_extension
    (hV.restricts i K.ι (MorphismProperty.monomorphisms.infer_property K.ι)) u' v' hu' hv' huv'
  refine ⟨(α_ _ _ _).hom ≫ w, ?_, ?_, ?_⟩
  · rw [Category.assoc, hw]
    exact (associator_hom_fst_assoc _ _ _ _)
  · change (((B i).left ⊗ Δ[n]) ◁ sm) ≫ _ ≫ w = u
    rw [associator_naturality_right_assoc, ← hi₁, MonoidalCategory.whiskerLeft_comp_assoc, hwu,
      hu₁]
    exact Iso.hom_inv_id_assoc _ _
  · change (sq.ι ▷ Δ[m]) ≫ _ ≫ w = v
    apply (sq.isPushout.map (tensorRight Δ[m])).hom_ext
    · change (sq.inl ▷ _) ≫ (sq.ι ▷ _) ≫ _ ≫ w = (sq.inl ▷ _) ≫ v
      rw [← comp_whiskerRight_assoc, sq.inl_ι]
      change (((B i).left ◁ sn) ▷ Δ[m]) ≫ _ ≫ w = _
      rw [associator_naturality_middle_assoc, ← hi₂, MonoidalCategory.whiskerLeft_comp_assoc, hwu,
        hu₂]
      exact Iso.hom_inv_id_assoc _ _
    · change (sq.inr ▷ _) ≫ (sq.ι ▷ _) ≫ _ ≫ w = (sq.inr ▷ _) ≫ v
      rw [← comp_whiskerRight_assoc, sq.inr_ι]
      change (((e i).left ▷ Δ[n]) ▷ Δ[m]) ≫ _ ≫ w = _
      rw [associator_naturality_left_assoc, hwv]
      exact Iso.hom_inv_id_assoc _ _

/-- The object of maps from `P` into the fibres of `V`. -/
abbrev power (P : SSet.{u}) (V : Over S) : Over S :=
  Over.mk (pullback.snd ((ihom P).map V.hom) (MonoidalClosed.curry (snd P S)))

/-- The restriction map between fibrewise powers. -/
abbrev powerMap {P Q : SSet.{u}} (a : P ⟶ Q) (V : Over S) : power Q V ⟶ power P V :=
  Over.homMk (pullback.lift (pullback.fst _ _ ≫ (MonoidalClosed.pre a).app V.left) (pullback.snd _ _)
    (by
      rw [Category.assoc, ← (MonoidalClosed.pre a).naturality, ← Category.assoc,
        pullback.condition, Category.assoc, MonoidalClosed.curry_pre_app]
      rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left, whiskerRight_snd]))
    (pullback.lift_snd _ _ _)

/-- The transpose of a family of maps into the fibres. -/
def toPower {P : SSet.{u}} {V : Over S} {Z : Over S} (u : Z.left ⊗ P ⟶ V.left)
    (hu : u ≫ V.hom = fst _ _ ≫ Z.hom) : Z ⟶ power P V :=
  Over.homMk (pullback.lift (MonoidalClosed.curry ((β_ P Z.left).hom ≫ u)) Z.hom (by
    rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left, Category.assoc, hu,
      ← Category.assoc, braiding_hom_fst, whiskerLeft_snd]))
    (pullback.lift_snd _ _ _)

/-- The family of maps into the fibres of a map into the power. -/
def ofPower {P : SSet.{u}} {V : Over S} {Z : Over S} (g : Z ⟶ power P V) :
    Z.left ⊗ P ⟶ V.left :=
  (β_ Z.left P).hom ≫ MonoidalClosed.uncurry (g.left ≫ pullback.fst _ _)

/-- The transposed family lies over the base. -/
theorem ofPower_comp {P : SSet.{u}} {V : Over S} {Z : Over S} (g : Z ⟶ power P V) :
    ofPower g ≫ V.hom = fst _ _ ≫ Z.hom := by
  rw [ofPower, Category.assoc, ← MonoidalClosed.uncurry_natural_right, Category.assoc, pullback.condition,
    ← Category.assoc g.left, ← MonoidalClosed.curry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd,
    ← Category.assoc (β_ Z.left P).hom, braiding_hom_snd]
  exact congrArg (fst _ _ ≫ ·) (Over.w g)

/-- Transposition is inverse to forming the family. -/
theorem ofPower_toPower {P : SSet.{u}} {V : Over S} {Z : Over S} (u : Z.left ⊗ P ⟶ V.left)
    (hu : u ≫ V.hom = fst _ _ ≫ Z.hom) : ofPower (toPower u hu) = u := by
  rw [ofPower, toPower]
  change _ ≫ MonoidalClosed.uncurry (pullback.lift _ _ _ ≫ pullback.fst _ _) = _
  rw [pullback.lift_fst, MonoidalClosed.uncurry_curry,
    SymmetricCategory.symmetry_assoc]

/-- Maps into a power are determined by their families. -/
theorem ofPower_injective {P : SSet.{u}} {V : Over S} {Z : Over S} {g g' : Z ⟶ power P V}
    (h : ofPower g = ofPower g') : g = g' :=
  Over.OverMorphism.ext (pullback.hom_ext
    (MonoidalClosed.uncurry_injective ((cancel_epi (β_ Z.left P).hom).1 h))
    ((Over.w g).trans (Over.w g').symm))

/-- The family of a composite with a map over the base. -/
theorem ofPower_comp_left {P : SSet.{u}} {V : Over S} {Z Z' : Over S} (j : Z ⟶ Z')
    (g : Z' ⟶ power P V) : ofPower (j ≫ g) = (j.left ▷ P) ≫ ofPower g := by
  rw [ofPower, ofPower, Over.comp_left, Category.assoc, MonoidalClosed.uncurry_natural_left,
    BraidedCategory.braiding_naturality_left_assoc]

/-- The family of a composite with a restriction map. -/
theorem ofPower_powerMap {P Q : SSet.{u}} (a : P ⟶ Q) {V : Over S} {Z : Over S}
    (g : Z ⟶ power Q V) : ofPower (g ≫ powerMap a V) = (Z.left ◁ a) ≫ ofPower g := by
  rw [ofPower, ofPower, Over.comp_left, Category.assoc]
  change _ ≫ MonoidalClosed.uncurry (g.left ≫ pullback.lift _ _ _ ≫ pullback.fst _ _) = _
  rw [pullback.lift_fst, ← Category.assoc g.left, MonoidalClosed.uncurry_pre_app, BraidedCategory.braiding_naturality_right_assoc]

/-- Restriction along every generating map is a trivial fibration on maps into a local
object. -/
theorem restricts_gen {V : Over S} (hV : IsLocal e V) :
    ∀ g, Restricts (gen e g) V
  | .inl ⟨_, k, _⟩ => restricts_of_leftAnodyne _
      (leftHornInclusions_le_leftAnodyne _ ⟨k.castSucc, Fin.castSucc_lt_last k⟩) hV.leftFibration
  | .inr (i, n) => restricts_cell e hV i n

/-- Restriction along every map generated by the generating maps is a trivial fibration on maps
into a local object. -/
theorem restricts_of_llp_rlp {j : X ⟶ Y} (hj : (MorphismProperty.ofHoms (gen e)).rlp.llp j)
    {V : Over S} (hV : IsLocal e V) : Restricts j V := by
  intro P Q a ha
  have : Mono a := ha
  have hp : (MorphismProperty.ofHoms (gen e)).rlp (powerMap a V) := by
    rintro _ _ _ ⟨g⟩
    refine ⟨fun {top bot} sq => ?_⟩
    obtain ⟨w, hw, hwu, hwv⟩ := exists_extension (restricts_gen e hV g a ha) (ofPower bot)
      (ofPower top) (ofPower_comp bot) (ofPower_comp top) (by
        rw [← ofPower_comp_left, ← ofPower_powerMap, sq.w])
    exact ⟨⟨⟨toPower w hw, ofPower_injective (by rw [ofPower_comp_left, ofPower_toPower, hwv]),
      ofPower_injective (by rw [ofPower_powerMap, ofPower_toPower, hwu])⟩⟩⟩
  refine hasLiftingProperty_restr _ _ _ fun u v hu hv huv => ?_
  have := hj _ hp
  have sq : CommSq (toPower v hv) j (powerMap a V) (toPower u hu) :=
    ⟨ofPower_injective (by rw [ofPower_powerMap, ofPower_comp_left, ofPower_toPower,
      ofPower_toPower, huv])⟩
  refine ⟨ofPower sq.lift, ofPower_comp _, ?_, ?_⟩
  · rw [← ofPower_powerMap, sq.fac_right, ofPower_toPower]
  · rw [← ofPower_comp_left, sq.fac_left, ofPower_toPower]

/-- The generating maps permit the small object argument. -/
theorem hasSmallObjectArgument_gen :
    HasSmallObjectArgument.{u} (MorphismProperty.ofHoms (gen e)) := by
  obtain ⟨κ, hκ, h⟩ := SSet.exists_isCardinalPresentable_over (genSource e)
  have : IsSmall.{u} (MorphismProperty.ofHoms (gen e)) := MorphismProperty.isSmall_ofHoms.{u} _
  have : Nonempty κ.ord.ToType := by
    rw [Ordinal.nonempty_toType_iff]
    simp [hκ.out.ne_zero]
  let _ := WellFoundedLT.toOrderBot κ.ord.ToType
  refine ⟨κ, hκ, inferInstance, { preservesColimit := ?_ }⟩
  rintro _ _ X' Y' _ ⟨g⟩ f hf
  have := h g
  have := preservesColimitsOfShape_of_isCardinalPresentable (genSource e g) κ κ.ord.ToType
  infer_instance

/-- Every simplicial set over `S` maps to a local left fibration so that restriction is a trivial
fibration on maps into any local left fibration. -/
theorem exists_localization (X : Over S) : ∃ (W : Over S) (j : X ⟶ W), IsLocal e W ∧
    ∀ V : Over S, IsLocal e V → Restricts j V := by
  have := hasSmallObjectArgument_gen e
  let F := MorphismProperty.factorizationData (MorphismProperty.ofHoms (gen e)).rlp.llp
    (MorphismProperty.ofHoms (gen e)).rlp (Over.mkIdTerminal.from X)
  refine ⟨F.Z, F.i, isLocal_of_rlp e ?_, fun V hV => restricts_of_llp_rlp e F.hi hV⟩
  have hp : F.p = Over.mkIdTerminal.from F.Z := Over.mkIdTerminal.hom_ext _ _
  exact hp ▸ F.hp

end InfinityCat.LeftLocalization
