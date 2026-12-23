import Canon.Lemmas.Links2.LittleDiscs.Operad
import Canon.Published2.LittleCubes.Symmetry
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Little discs of dimension one are little cubes

A little disc of the real line is an interval.
-/

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat Operad Metric
open Published2.LittleDiscs.Operation (code)

noncomputable section

namespace Published2.LittleDiscs

/-- A little disc of the real line as a rectilinear embedding of the open interval `(-1, 1)`. -/
def toCube (d : LittleDisk ℝ) : RectEmb 1 :=
  .ofCoeff (fun _ => d.radius) (fun _ => d.centre) (fun _ => d.radius_pos) fun _ => by
    have h := abs_le.1 (le_sub_iff_add_le'.2 d.radius_add_norm_le)
    constructor <;> linarith [h.1, h.2]

/-- A rectilinear embedding of the open interval `(-1, 1)` as a little disc of the real line. -/
def ofCube (c : RectEmb 1) : LittleDisk ℝ where
  radius := c.scale 0
  centre := c.shift 0
  radius_pos := c.scale_pos 0
  radius_add_norm_le := by
    have h := c.shift_bounds 0
    have : ‖c.shift 0‖ ≤ 1 - c.scale 0 := abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
    linarith
  radius_eq_one h := (not_subsingleton ℝ h).elim

/-- The little discs of the real line are the rectilinear embeddings of the interval. -/
def cubeHomeo : LittleDisk ℝ ≃ₜ RectEmb 1 where
  toFun := toCube
  invFun := ofCube
  left_inv _ := rfl
  right_inv c := RectEmb.ext (funext fun i => congrArg c.scale (Subsingleton.elim _ _))
    (funext fun i => congrArg c.shift (Subsingleton.elim _ _))
  continuous_toFun := by
    have h : Continuous fun d : LittleDisk ℝ => (d.radius, d.centre) := continuous_induced_dom
    exact Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun _ => continuous_fst.comp h)
      (continuous_pi fun _ => continuous_snd.comp h)) _
  continuous_invFun := continuous_induced_rng.2
    (((continuous_apply 0).comp RectEmb.continuous_scale).prodMk
      ((continuous_apply 0).comp RectEmb.continuous_shift))

theorem disjoint_toCube_iff (d e : LittleDisk ℝ) :
    Disjoint (toCube d).image (toCube e).image ↔ d.Apart e := by
  have h (d : LittleDisk ℝ) : (toCube d).image = (fun x : Fin 1 → ℝ => x 0) ⁻¹'
      ball d.centre d.radius := by
    rw [RectEmb.image_eq, Real.ball_eq_Ioo]
    ext x
    simp only [Set.mem_pi, Set.mem_univ, forall_const, Fin.forall_fin_one, Set.mem_preimage]
    rfl
  rw [h, h]
  refine ⟨fun hd => ?_, fun hd => hd.preimage _⟩
  exact (Set.disjoint_preimage_iff fun r => ⟨fun _ => r, rfl⟩).1 hd

variable {m n : ℕ}

/-- What an operation does to a disc of the real line, as what a morphism does to a cube. -/
def slotToCube (x : Option (Fin n × LittleDisk ℝ × Unit)) : CubeFam.Slot 1 n :=
  (code x).map id fun x => ⟨x.1, toCube x.2.1⟩

theorem slotToCube_eq_inr {x : Option (Fin n × LittleDisk ℝ × Unit)} {j : Fin n} {c : RectEmb 1}
    (h : slotToCube x = Sum.inr ⟨j, c⟩) : ∃ d, x = some (j, d, ()) ∧ toCube d = c := by
  rcases x with _ | ⟨j', d, _⟩
  · exact (Sum.inl_ne_inr h).elim
  · cases Sum.inr.inj h
    exact ⟨d, rfl, rfl⟩

/-- The spaces of operations of little discs of the real line are the spaces of morphisms of little
cubes. -/
def operationHomeo (m n : ℕ) : Operation ℝ Unit (Fin m) (Fin n) ≃ₜ CubeFam.Hom 1 m n where
  toFun c := ⟨fun s => slotToCube (c.slot s), fun i i' j c₁ c₂ hii' h h' => by
    obtain ⟨d, hd, rfl⟩ := slotToCube_eq_inr h
    obtain ⟨d', hd', rfl⟩ := slotToCube_eq_inr h'
    exact (disjoint_toCube_iff d d').2 (c.apart i i' j _ _ hii' hd hd')⟩
  invFun f := ⟨fun s => (f.1 s).elim (fun _ => none) fun x => some (x.1, ofCube x.2, ()), by
    have h (s j) (d : LittleDisk ℝ × Unit) : (f.1 s).elim (fun _ => none)
        (fun x => some (x.1, ofCube x.2, ())) = some (j, d) → f.1 s = Sum.inr ⟨j, toCube d.1⟩ := by
      rcases f.1 s with _ | ⟨j', c⟩
      · exact fun hs => (Option.some_ne_none _ hs.symm).elim
      · intro hs
        cases Option.some.inj hs
        exact congrArg (fun c => (Sum.inr ⟨j', c⟩ : CubeFam.Slot 1 n))
          (cubeHomeo.apply_symm_apply c).symm
    exact fun i i' j d d' hii' hi hi' => (disjoint_toCube_iff _ _).1
      (f.2 i i' j _ _ hii' (h i j d hi) (h i' j d' hi'))⟩
  left_inv c := Operation.ext (funext fun s => by
    show Sum.elim _ _ (slotToCube (c.slot s)) = c.slot s
    rcases c.slot s <;> rfl)
  right_inv f := Subtype.ext (funext fun s => by
    show slotToCube (Sum.elim _ _ (f.1 s)) = f.1 s
    rcases f.1 s with _ | ⟨j, c⟩
    · rfl
    · exact congrArg (fun c => (Sum.inr ⟨j, c⟩ : CubeFam.Slot 1 n)) (cubeHomeo.apply_symm_apply c))
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun s => ?_) _
    have h : Continuous fun x : Unit ⊕ (Σ _ : Fin n, LittleDisk ℝ × Unit) =>
        (x.map id fun x => ⟨x.1, toCube x.2.1⟩ : CubeFam.Slot 1 n) :=
      continuous_id.sumMap (continuous_sigma fun j => continuous_sigmaMk.comp
        (cubeHomeo.continuous.comp continuous_fst))
    exact h.comp ((continuous_apply s).comp Operation.isInducing_code_slot.continuous)
  continuous_invFun := by
    refine Operation.isInducing_code_slot.continuous_iff.2 (continuous_pi fun s => ?_)
    have h : Continuous fun x : CubeFam.Slot 1 n =>
        (x.map id fun x => ⟨x.1, ofCube x.2, ()⟩ : Unit ⊕ (Σ _ : Fin n, LittleDisk ℝ × Unit)) :=
      continuous_id.sumMap (continuous_sigma fun j => continuous_sigmaMk.comp
        (cubeHomeo.symm.continuous.prodMk continuous_const))
    refine (h.comp ((continuous_apply s).comp continuous_subtype_val)).congr fun f => ?_
    show Sum.map _ _ (f.1 s) = Operation.code (Sum.elim _ _ (f.1 s))
    rcases f.1 s <;> rfl

theorem operationHomeo_comp {l m n : ℕ} (c : Operation ℝ Unit (Fin l) (Fin m))
    (c' : Operation ℝ Unit (Fin m) (Fin n)) : operationHomeo l n (c'.comp 1 c) =
      (operationHomeo l m c).comp (operationHomeo m n c') := by
  refine Subtype.ext (funext fun s => ?_)
  show slotToCube ((c.slot s).bind _) = CubeFam.Slot.comp _ (slotToCube (c.slot s))
  rcases c.slot s with _ | ⟨j, d, _⟩
  · rfl
  · show slotToCube ((c'.slot j).map _) = Sum.map _ _ (slotToCube (c'.slot j))
    rcases c'.slot j <;> rfl

theorem operationHomeo_id (n : ℕ) :
    operationHomeo n n (.ofEquiv (.refl _)) = CubeFam.Hom.id 1 n :=
  Subtype.ext (funext fun i => congrArg (fun c => (Sum.inr ⟨i, c⟩ : CubeFam.Slot 1 n))
    (RectEmb.ext rfl rfl))

theorem operationHomeo_symm_id (n : ℕ) :
    (operationHomeo n n).symm (CubeFam.Hom.id 1 n) = .ofEquiv (.refl _) :=
  (operationHomeo n n).symm_apply_eq.2 (operationHomeo_id n).symm

theorem operationHomeo_symm_comp {l m n : ℕ} (f : CubeFam.Hom 1 l m) (g : CubeFam.Hom 1 m n) :
    (operationHomeo l n).symm (f.comp g) =
      ((operationHomeo m n).symm g).comp 1 ((operationHomeo l m).symm f) := by
  refine (operationHomeo l n).symm_apply_eq.2 (Eq.trans ?_ (operationHomeo_comp _ _).symm)
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- The spaces of morphisms from `m` to `n` in the two categories of operators agree. -/
def homIso (m n : ℕ) :
    TopCat.of (Operation ℝ Unit (Fin m) (Fin n)) ≅ TopCat.of (CubeFam.Hom 1 m n) :=
  TopCat.isoOfHomeo (operationHomeo m n)

/-- The little discs of the real line as little cubes, on the simplicial categories of operators. -/
def toCubes : EnrichedFunctor SSet.{0} (UnframedOperators ℝ) (CubeFam 1) where
  obj n := n
  map m n := TopCat.toSSet.map (homIso m n).hom
  map_id n := by
    refine toSSet_map_id (f := (homIso n n).hom) (ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact operationHomeo_id n
  map_comp l m n := by
    refine toSSet_map_comp (f := (homIso l m).hom) (g := (homIso m n).hom)
      (h := (homIso l n).hom) (ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact operationHomeo_comp (l := l) (m := m) (n := n) x.1 x.2

/-- The little cubes of dimension one as little discs of the real line, on the simplicial categories
of operators. -/
def ofCubes : EnrichedFunctor SSet.{0} (CubeFam 1) (UnframedOperators ℝ) where
  obj n := n
  map m n := TopCat.toSSet.map (homIso m n).inv
  map_id n := by
    refine toSSet_map_id (f := (homIso n n).inv) (ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact operationHomeo_symm_id n
  map_comp l m n := by
    refine toSSet_map_comp (f := (homIso l m).inv) (g := (homIso m n).inv)
      (h := (homIso l n).inv) (ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact operationHomeo_symm_comp (l := l) (m := m) (n := n) x.1 x.2

theorem toCubes_comp_ofCubes :
    toCubes.comp SSet ofCubes = EnrichedFunctor.id SSet (UnframedOperators ℝ) :=
  EnrichedFunctor.ext _ (fun _ => rfl) fun m n => (Category.comp_id _).trans
    ((TopCat.toSSet.map_comp _ _).symm.trans
      ((congrArg TopCat.toSSet.map (homIso m n).hom_inv_id).trans (TopCat.toSSet.map_id _)))

theorem ofCubes_comp_toCubes :
    ofCubes.comp SSet toCubes = EnrichedFunctor.id SSet (CubeFam 1) :=
  EnrichedFunctor.ext _ (fun _ => rfl) fun m n => (Category.comp_id _).trans
    ((TopCat.toSSet.map_comp _ _).symm.trans
      ((congrArg TopCat.toSSet.map (homIso m n).inv_hom_id).trans (TopCat.toSSet.map_id _)))

/-- The ∞-operad of little discs of the real line is the ∞-operad of little cubes of dimension one.
-/
def operadIso : operad 1 (continuous_one_apply ℝ) ≅ LittleCubesOperad 1 where
  hom := { app _ := ↾fun s => s.comp SSet toCubes
           naturality _ _ _ := rfl }
  inv := { app _ := ↾fun s => s.comp SSet ofCubes
           naturality _ _ _ := rfl }
  hom_inv_id := by
    ext d S
    refine (congrArg (EnrichedFunctor.comp SSet S) toCubes_comp_ofCubes).trans ?_
    exact EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ =>
      (Category.comp_id _).trans (Category.comp_id _)
  inv_hom_id := by
    ext d S
    refine (congrArg (EnrichedFunctor.comp SSet S) ofCubes_comp_toCubes).trans ?_
    exact EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ =>
      (Category.comp_id _).trans (Category.comp_id _)

/-- The functor to little cubes sends an operation to the morphism of little cubes that it is. -/
theorem underlying_toCubes_map {m n : UnframedOperators ℝ} (c : m ⟶ n) :
    (CoherentNerve.underlying toCubes).map c = (homIso m n).hom c := by
  rw [CoherentNerve.underlying_map, Operators.homEquiv'_eq]
  exact CubeFam.homEquiv'_symm_eq _

theorem index_operationHomeo {m n : ℕ} (c : Operation ℝ Unit (Fin m) (Fin n)) :
    CubeFam.Hom.index (operationHomeo m n c) = c.index := by
  funext i
  show CubeFam.Slot.index (slotToCube (c.slot i)) = (c.slot i).map Prod.fst
  rcases c.slot i <;> rfl

theorem indexFunctor_map_toCubes {m n : UnframedOperators ℝ} (c : m ⟶ n) :
    (CubeFam.indexFunctor 1).map ((CoherentNerve.underlying toCubes).map c) =
      (Operators.indexFunctor 1 (continuous_one_apply ℝ)).map c :=
  (congrArg (CubeFam.indexFunctor 1).map (underlying_toCubes_map c)).trans
    (index_operationHomeo (m := m) (n := n) c)

/-- The isomorphism lies over the nerve of pointed finite sets. -/
theorem operadIso_hom_proj :
    operadIso.hom ≫ LittleCubesOperad.proj 1 = operad.proj 1 (continuous_one_apply ℝ) := by
  ext d S
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_
  refine (congrArg (CubeFam.indexFunctor 1).map (CoherentNerve.underlying_comp_map _ _ _)).trans ?_
  exact indexFunctor_map_toCubes _

theorem toCube_moveCentre_neg (d : LittleDisk ℝ) :
    toCube (moveCentre (LinearIsometryEquiv.neg ℝ) d) = LittleCubes.conj (-1) 1 (toCube d) := by
  refine RectEmb.ext rfl (funext fun _ => ?_)
  show -d.centre = (((-1 : ℤˣ) : ℤ) : ℝ) * d.centre
  simp

theorem operationHomeo_rotate_neg {m n : ℕ} (c : Operation ℝ Unit (Fin m) (Fin n)) :
    (operationHomeo m n (c.rotate (LinearIsometryEquiv.neg ℝ))).1 = fun i =>
      ((operationHomeo m n c).1 i).map id fun s => ⟨s.1, LittleCubes.conj (-1) 1 s.2⟩ := by
  funext i
  show slotToCube ((c.slot i).map _) = Sum.map _ _ (slotToCube (c.slot i))
  rcases c.slot i with _ | ⟨j, d, _⟩
  · rfl
  · exact congrArg (fun c => (Sum.inr ⟨j, c⟩ : CubeFam.Slot 1 n)) (toCube_moveCentre_neg d)

theorem rotateFunctor_neg : (rotateFunctor (LinearIsometryEquiv.neg ℝ)).comp SSet toCubes =
    toCubes.comp SSet (LittleCubes.conjFunctor (-1) 1) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun m n => (Category.comp_id _).trans ?_
  refine (TopCat.toSSet.map_comp _ _).symm.trans (Eq.trans ?_ (TopCat.toSSet.map_comp _ _))
  refine congrArg TopCat.toSSet.map (ConcreteCategory.hom_ext _ _ fun c => ?_)
  exact Subtype.ext (operationHomeo_rotate_neg (m := m) (n := n) c)

/-- The reflection of the real line acts on the little discs as on the little cubes. -/
theorem rotateOperad_neg :
    rotateOperad (LinearIsometryEquiv.neg ℝ) ≫ operadIso.hom =
      operadIso.hom ≫ LittleCubes.conjOperad (-1) 1 := by
  ext d S
  exact congrArg (EnrichedFunctor.comp SSet S) rotateFunctor_neg

end Published2.LittleDiscs
