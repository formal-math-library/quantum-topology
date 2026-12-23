import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Basic
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.DiscSpace
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.FramedDiscs
import Canon.Published2.LittleDiscs.RightModule

/-!
# Systems of discs as right modules over the little discs

The proofs on factorization homology use systems of discs: a space of families of `r` discs for
every `r`, on which the configurations of smaller round discs act.  These are the official right
modules over the little discs operad of the plane, with frames in its rotations.

## Main definitions

* `Published2.Links.RightModule.rotations`: the rotations of the plane as a group of frames.
* `Published2.Links.RightModule.config`: the configurations of round discs are the official
  embeddings of discs in discs.

## Main results

* `Published2.Links.RightModule.equivalence`: systems of discs and their maps are official right
  modules and their maps.
* `Published2.Links.RightModule.discIso`: the discs embedded in an oriented surface are the same
  right module.
-/

open CategoryTheory Opposite Operad Metric Canon
open FactorizationHomology.Bridge (DiscSystem compConfig config_eq_of_toFun toFun_compConfig
  toFun_relabel_one)
open Published2.LittleDiscs
open Published2.Links.DiscSpace (Agree coords discHomeomorph)

noncomputable section

namespace Published2.Links.RightModule

universe u

section Isometry

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup E']
  [InnerProductSpace ℝ E'] (φ : E ≃ₗᵢ[ℝ] E') {G S T : Type*}

/-- The image of a little disc under a linear isometry. -/
def mapDisk (d : LittleDisk E) : LittleDisk E' where
  radius := d.radius
  centre := φ d.centre
  radius_pos := d.radius_pos
  radius_add_norm_le := by
    rw [φ.norm_map]
    exact d.radius_add_norm_le
  radius_eq_one _ := d.radius_eq_one φ.toEquiv.subsingleton

/-- The image of an operation of the little discs under a linear isometry. -/
def mapOperation (c : Operation E G S T) : Operation E' G S T :=
  ⟨fun s => (c.slot s).map fun x => (x.1, mapDisk φ x.2.1, x.2.2), by
    intro s s' t d d' hs h h'
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h h'
    obtain ⟨⟨t, x⟩, hx, rfl, rfl⟩ := h
    obtain ⟨⟨t', x'⟩, hx', rfl, rfl⟩ := h'
    have := (LittleDisk.apart_iff _ _).1 (c.apart s s' _ x x' hs hx hx')
    refine (LittleDisk.apart_iff _ _).2 ?_
    simpa only [mapDisk, ← map_sub, φ.norm_map] using this⟩

theorem mapOperation_symm (c : Operation E G S T) :
    mapOperation φ.symm (mapOperation φ c) = c := by
  refine Operation.ext (funext fun s => ?_)
  change ((c.slot s).map _).map _ = c.slot s
  generalize c.slot s = x
  cases x
  · rfl
  · exact congrArg some (Prod.ext rfl (Prod.ext (LittleDisk.ext rfl (φ.symm_apply_apply _)) rfl))

variable [TopologicalSpace G]

theorem continuous_mapOperation :
    Continuous fun c : {c : Operation E G S T // ∀ s, (c.slot s).isSome} =>
      (⟨mapOperation φ c.1, fun s => by simpa [mapOperation] using c.2 s⟩ :
        {c : Operation E' G S T // ∀ s, (c.slot s).isSome}) := by
  have hd : Continuous fun d : LittleDisk E => (d.radius, d.centre) := continuous_induced_dom
  have hφ : Continuous (mapDisk φ) :=
    continuous_induced_rng.2 (hd.fst.prodMk (φ.continuous.comp hd.snd))
  have hσ : Continuous fun x : Σ _ : T, LittleDisk E × G =>
      (⟨x.1, mapDisk φ x.2.1, x.2.2⟩ : Σ _ : T, LittleDisk E' × G) :=
    continuous_sigma fun t => continuous_sigmaMk.comp
      ((hφ.comp continuous_fst).prodMk continuous_snd)
  exact Operation.continuous_iff_slot.2 fun s =>
    (hσ.comp (Operation.continuous_slot s)).congr fun c => by simp [mapOperation]

/-- A linear isometry identifies the spaces of the operations that forget no disc. -/
def homeomorph : {c : Operation E G S T // ∀ s, (c.slot s).isSome} ≃ₜ
    {c : Operation E' G S T // ∀ s, (c.slot s).isSome} where
  toFun c := ⟨mapOperation φ c.1, fun s => by simpa [mapOperation] using c.2 s⟩
  invFun c := ⟨mapOperation φ.symm c.1, fun s => by simpa [mapOperation] using c.2 s⟩
  left_inv c := Subtype.ext (mapOperation_symm φ c.1)
  right_inv c := Subtype.ext (mapOperation_symm φ.symm c.1)
  continuous_toFun := continuous_mapOperation φ
  continuous_invFun := continuous_mapOperation φ.symm

end Isometry

/-- The rotations of the plane, as a group of frames. -/
def rotations : Circle →* (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) where
  toFun a := coords.symm.trans ((rotation a).trans coords)
  map_one' := by ext; simp
  map_mul' a b := by ext; simp

theorem continuous_rotations :
    Continuous fun p : Circle × EuclideanSpace ℝ (Fin 2) => rotations p.1 p.2 :=
  coords.continuous.comp (continuous_fst.smul (coords.symm.continuous.comp continuous_snd))

theorem det_rotations_pos (a : Circle) :
    0 < LinearMap.det (rotations a).toLinearEquiv.toLinearMap := by
  have h := LinearMap.det_conj (rotation a).toLinearEquiv.toLinearMap coords.toLinearEquiv
  rw [det_rotation] at h
  exact h.symm ▸ one_pos

variable {q s r : ℕ}

/-- The configurations of `s` smaller round discs in `r` unit discs are the official embeddings of
`s` discs in `r` discs. -/
def config (s r : ℕ) : DiscConfiguration s r ≃ₜ ((⟨s⟩ : Discs rotations) ⟶ ⟨r⟩) :=
  (FramedDiscs.homeomorph s r).trans (homeomorph coords)

/-- Copies of the unit disc of `ℝ²` are copies of the unit disc of the complex plane. -/
def copies (r : ℕ) : Fin r × unitBall 2 ≃ₜ Fin r × PlaneDisc :=
  DiscSpace.copies r

theorem toFun_copies (c : DiscConfiguration s r) (p : Fin s × unitBall 2) :
    c.toFun (copies s p) = copies r ((config s r c).1.whole rotations (config s r c).2 p) := by
  obtain ⟨i, x⟩ := p
  have hc := (FramedDiscs.homeomorph s r c).2
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hc i)
  have hy' : (config s r c).1.slot i = some (y.1, mapDisk coords y.2.1, y.2.2) :=
    congrArg (Option.map fun x : Fin r × LittleDisk ℂ × Circle =>
      (x.1, mapDisk coords x.2.1, x.2.2)) hy
  refine (FramedDiscs.toFun_eq c i (discHomeomorph x)).trans ((Operation.whole_eq hc hy _).trans ?_)
  rw [Operation.whole_eq _ hy']
  refine Prod.ext rfl (Subtype.ext (coords.injective ?_))
  refine Eq.trans ?_ (coords.apply_symm_apply _).symm
  rw [map_add, map_smul]
  rfl

/-- A configuration of the proofs and the official embedding are the same map of discs. -/
theorem toFun_config_symm (c : (⟨s⟩ : Discs rotations) ⟶ ⟨r⟩) (p : Fin s × unitBall 2) :
    ((config s r).symm c).toFun (copies s p) = copies r (c.1.whole rotations c.2 p) := by
  rw [toFun_copies, Homeomorph.apply_symm_apply]

theorem config_symm_comp (c : (⟨q⟩ : Discs rotations) ⟶ ⟨s⟩) (d : (⟨s⟩ : Discs rotations) ⟶ ⟨r⟩) :
    (config q r).symm (c ≫ d) = compConfig ((config q s).symm c) ((config s r).symm d) := by
  refine config_eq_of_toFun fun p => ?_
  obtain ⟨p, rfl⟩ := (copies q).surjective p
  rw [toFun_config_symm, toFun_compConfig, toFun_config_symm, toFun_config_symm]
  exact congrArg _ (Operation.whole_comp d.2 c.2 p)

theorem config_symm_id (r : ℕ) : (config r r).symm (𝟙 _) = DiscConfiguration.relabel 1 := by
  refine config_eq_of_toFun fun p => ?_
  obtain ⟨p, rfl⟩ := (copies r).surjective p
  rw [toFun_config_symm, toFun_relabel_one]
  exact congrArg _ (Operation.whole_ofEquiv_refl p)

/-- To put discs in discs one after the other is to compose the official embeddings. -/
theorem config_compConfig (c : DiscConfiguration q s) (d : DiscConfiguration s r) :
    config q r (compConfig c d) = config q s c ≫ config s r d :=
  (config q r).symm.injective (by simp [config_symm_comp])

theorem config_relabel_one (r : ℕ) : config r r (DiscConfiguration.relabel 1) = 𝟙 _ :=
  (config r r).symm.injective (by simp [config_symm_id])

/-- The systems of discs with the maps, identities and composites of the proofs. -/
instance : Category DiscSystem.{u} where
  Hom := DiscSystem.Map
  id := DiscSystem.Map.id
  comp := DiscSystem.Map.comp

/-- The official right module of a system of discs: embeddings of discs act as configurations. -/
def toRightModule : DiscSystem.{u} ⥤ RightModule.{u} rotations where
  obj S :=
    { obj :=
        { obj k := .of (S.Y k.unop.card)
          map c := TopCat.ofHom (S.pre ((config _ _).symm c.unop))
          map_id k := TopCat.ext fun y =>
            (congrArg (fun c => S.pre c y) (config_symm_id _)).trans (S.pre_one y)
          map_comp c d := TopCat.ext fun y =>
            (congrArg (fun c => S.pre c y) (config_symm_comp d.unop c.unop)).trans
              (S.pre_pre _ _ y).symm }
      property _ _ := S.continuous_pre.comp
        (((config _ _).symm.continuous.comp continuous_fst).prodMk continuous_snd) }
  map φ := ObjectProperty.homMk
    { app _ := TopCat.ofHom (φ.toMap _)
      naturality _ _ c := TopCat.ext fun y => φ.toMap_pre ((config _ _).symm c.unop) y }

/-- The system of discs of an official right module. -/
def ofRightModule : RightModule.{u} rotations ⥤ DiscSystem.{u} where
  obj M :=
    { Y r := M.obj.obj (op ⟨r⟩)
      pre c := (M.obj.map (config _ _ c).op).hom
      pre_pre c d y := by
        rw [config_compConfig]
        exact (ConcreteCategory.congr_hom (M.obj.map_comp (config _ _ d).op (config _ _ c).op)
          y).symm
      pre_one y := by
        rw [config_relabel_one]
        exact ConcreteCategory.congr_hom (M.obj.map_id _) y
      continuous_pre := (M.property _ _).comp
        (((config _ _).continuous.comp continuous_fst).prodMk continuous_snd) }
  map φ :=
    { toMap r := (φ.hom.app (op ⟨r⟩)).hom
      toMap_pre c y := ConcreteCategory.congr_hom (φ.hom.naturality (config _ _ c).op) y }

/-- **Systems of discs** with their maps are the official right modules over the little discs of the
plane, with frames in its rotations. -/
def equivalence : DiscSystem.{u} ≌ RightModule.{u} rotations where
  functor := toRightModule
  inverse := ofRightModule
  unitIso := NatIso.ofComponents fun S =>
    { hom := ⟨fun _ => .id _, fun c y =>
        congrArg (fun c => S.pre c y) ((config _ _).symm_apply_apply c).symm⟩
      inv := ⟨fun _ => .id _, fun c y =>
        congrArg (fun c => S.pre c y) ((config _ _).symm_apply_apply c)⟩ }
  counitIso := NatIso.ofComponents fun M =>
    ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ => Iso.refl _) fun {k l} f =>
      (Category.comp_id _).trans ((congrArg (fun c : l.unop ⟶ k.unop => M.obj.map c.op)
        ((config _ _).apply_symm_apply f.unop)).trans (Category.id_comp _).symm))

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {o : SurfaceOrientation S} {oS : Manifold.Orientation I S}

/-- **Embedded discs.**  The system of the discs embedded in an oriented surface is the official
right module of these discs: an embedding of `k` copies of the unit disc of `ℂ` corresponds to the
same embedding of copies of the unit disc of `ℝ²`. -/
def discIso (h : Agree o oS) : toRightModule.obj (DiscSystem.disc o) ≅
    RightModule.embeddings continuous_rotations det_rotations_pos oS :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun k => TopCat.isoOfHomeo (DiscSpace.homeomorph h k.unop.card)) fun c =>
      TopCat.ext fun e => Subtype.ext (ContinuousMap.ext fun p =>
        congrArg e.1 (toFun_config_symm c.unop p)))

end Published2.Links.RightModule

end
