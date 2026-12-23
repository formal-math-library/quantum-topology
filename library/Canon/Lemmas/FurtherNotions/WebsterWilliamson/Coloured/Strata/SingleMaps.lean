import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.Refinements

/-!
# Maps from an object to a complex

Let an object of an abelian category be placed in the degree `n`. A map from it to a complex in the
derived category gives a map to the cohomology of the complex in the degree `n`. Up to epimorphisms,
the maps to the complex and to its cohomology are the same.

## Main definitions

* `FurtherNotions.WebsterWilliamson.toHomology f`: the map to the cohomology.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_epi_toHomology_eq`: up to an epimorphism, every map to the
  cohomology comes from one to the complex.
* `FurtherNotions.WebsterWilliamson.exists_epi_map_comp_eq_zero`: up to an epimorphism, a map to the
  complex is zero, if the map to the cohomology is zero.
-/

universe w v u

open CategoryTheory Limits DerivedCategory

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {A : Type u} [Category.{v} A] [Abelian A] {X X' : A} {n : ℤ}

section Complex

variable {M : CochainComplex A ℤ}

/-- The map of complexes that a cocycle gives. -/
def cocycleHom {z : X ⟶ M.X n} (hz : z ≫ M.d n (n + 1) = 0) :
    (HomologicalComplex.single A (.up ℤ) n).obj X ⟶ M :=
  HomologicalComplex.mkHomFromSingle z (by
    rintro _ rfl
    exact hz)

theorem single_map_comp_cocycleHom (e : X' ⟶ X) {z : X ⟶ M.X n} (hz : z ≫ M.d n (n + 1) = 0) :
    (HomologicalComplex.single A (.up ℤ) n).map e ≫ cocycleHom hz =
      cocycleHom (z := e ≫ z) (by rw [Category.assoc, hz, comp_zero]) :=
  HomologicalComplex.from_single_hom_ext <| by
    simp [cocycleHom, HomologicalComplex.single_map_f_self]

theorem cocycleHom_comp {z : X ⟶ M.X n} (hz : z ≫ M.d n (n + 1) = 0) {M' : CochainComplex A ℤ}
    (f : M ⟶ M') : cocycleHom hz ≫ f = cocycleHom (z := z ≫ f.f n) (by
      rw [Category.assoc, f.comm, reassoc_of% hz, zero_comp]) :=
  HomologicalComplex.from_single_hom_ext (by simp [cocycleHom])

theorem homologyMap_cocycleHom {z : X ⟶ M.X n} (hz : z ≫ M.d n (n + 1) = 0) :
    (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) n X).inv ≫
      HomologicalComplex.homologyMap (cocycleHom hz) n =
        M.liftCycles z (n + 1) (by simp) hz ≫ M.homologyπ n := by
  rw [← HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ, Category.assoc,
    HomologicalComplex.homologyπ_naturality, ← Category.assoc]
  congr 1
  rw [← cancel_mono (M.iCycles n), Category.assoc, HomologicalComplex.cyclesMap_i,
    HomologicalComplex.liftCycles_i, HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc]
  simp [cocycleHom]

end Complex

variable [HasDerivedCategory.{w} A]

section

variable {M : CochainComplex A ℤ}

/-- A boundary gives the zero map. -/
theorem Q_map_cocycleHom_eq_zero {m : ℤ} (hm : m + 1 = n) (y : X ⟶ M.X m)
    {z : X ⟶ M.X n} (hz : z ≫ M.d n (n + 1) = 0) (hy : y ≫ M.d m n = z) :
    Q.map (cocycleHom hz) = 0 := by
  refine (Q_map_eq_of_homotopy A ((CochainComplex.HomComplex.Cochain.equivHomotopy _ 0).symm
    ⟨CochainComplex.HomComplex.Cochain.fromSingleMk (p := n) (n := -1) y (by lia), ?_⟩)).trans
      (Q.map_zero _ _)
  rw [CochainComplex.HomComplex.Cochain.δ_fromSingleMk (n := -1) _ _ 0 n (add_zero n), hy,
    CochainComplex.HomComplex.Cochain.ofHom_zero, add_zero]
  refine (CochainComplex.HomComplex.Cochain.fromSingleEquiv (add_zero n)).injective ?_
  rw [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
  refine (congrArg ((HomologicalComplex.singleObjXSelf _ n _).inv ≫ ·)
    (CochainComplex.HomComplex.Cochain.ofHom_v _ n)).trans ?_
  simp [cocycleHom]

/-- Up to an epimorphism, every map from an object to a complex comes from a cocycle. -/
theorem exists_epi_Q_map_cocycleHom_eq
    (f : Q.obj ((HomologicalComplex.single A (.up ℤ) n).obj X) ⟶ Q.obj M) :
    ∃ (X' : A) (e : X' ⟶ X) (_ : Epi e) (z : X' ⟶ M.X n) (hz : z ≫ M.d n (n + 1) = 0),
      Q.map ((HomologicalComplex.single A (.up ℤ) n).map e) ≫ f = Q.map (cocycleHom hz) := by
  obtain ⟨L, hL, s, hs, g, rfl⟩ := right_fac_of_isStrictlyLE f n
  have := (isIso_Q_map_iff_quasiIso A s).1 hs
  let e : L.X n ⟶ X := s.f n ≫ (HomologicalComplex.singleObjXSelf _ n X).hom
  have he : Epi e := by
    obtain ⟨_, π, hπ, x, -, y, h⟩ :=
      (HomologicalComplex.epi_homologyMap_iff_up_to_refinements (φ := s) (n - 1) n (n + 1) (by simp)
        (by simp)).1 inferInstance (HomologicalComplex.singleObjXSelf _ n X).inv (by simp)
    rw [HomologicalComplex.single_obj_d, comp_zero, add_zero] at h
    have : Epi (x ≫ s.f n) := h ▸ epi_comp _ _
    have := epi_of_epi x (s.f n)
    exact epi_comp _ _
  have hd : 𝟙 (L.X n) ≫ L.d n (n + 1) = 0 :=
    (L.isZero_of_isStrictlyLE n (n + 1) (by simp)).eq_of_tgt _ _
  refine ⟨L.X n, e, he, 𝟙 _ ≫ g.f n, by
    rw [Category.assoc, g.comm, reassoc_of% hd, zero_comp, comp_zero], ?_⟩
  have h₁ : cocycleHom hd ≫ s = (HomologicalComplex.single A (.up ℤ) n).map e := by
    refine HomologicalComplex.from_single_hom_ext ?_
    rw [HomologicalComplex.single_map_f_self]
    simp [cocycleHom, e]
  rw [← h₁, Q.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, ← Q.map_comp, cocycleHom_comp]

end

variable (n) in
/-- The cohomology of a complex in the derived category. -/
def homologyQIso (M : CochainComplex A ℤ) : (homologyFunctor A n).obj (Q.obj M) ≅ M.homology n :=
  (homologyFunctorFactors A n).app M

theorem homologyQIso_inv_naturality {M M' : CochainComplex A ℤ} (f : M ⟶ M') :
    (homologyQIso n M).inv ≫ (homologyFunctor A n).map (Q.map f) =
      HomologicalComplex.homologyMap f n ≫ (homologyQIso n M').inv :=
  ((homologyFunctorFactors A n).inv.naturality f).symm

variable (X n) in
/-- The cohomology of an object as a complex. -/
def singleHomologyIso : (Plus.homologyFunctor A n).obj ((Plus.singleFunctor A n).obj X) ≅ X :=
  (homologyQIso n ((HomologicalComplex.single A (.up ℤ) n).obj X) ≪≫
    HomologicalComplex.singleObjHomologySelfIso (.up ℤ) n X :)

theorem singleHomologyIso_inv_naturality (e : X' ⟶ X) : (singleHomologyIso X' n).inv ≫
    (Plus.homologyFunctor A n).map ((Plus.singleFunctor A n).map e) =
      e ≫ (singleHomologyIso X n).inv := by
  let s := HomologicalComplex.single A (.up ℤ) n
  have h : ((HomologicalComplex.singleObjHomologySelfIso (.up ℤ) n X').inv ≫
      (homologyQIso n (s.obj X')).inv) ≫ (homologyFunctor A n).map (Q.map (s.map e)) =
        e ≫ (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) n X).inv ≫
          (homologyQIso n (s.obj X)).inv := by
    rw [Category.assoc, homologyQIso_inv_naturality, ← Category.assoc, ← Category.assoc,
      HomologicalComplex.singleObjHomologySelfIso_inv_naturality]
  exact h

/-- The map to the cohomology that a map from an object gives. -/
def toHomology {K : Plus A} (f : (Plus.singleFunctor A n).obj X ⟶ K) :
    X ⟶ (Plus.homologyFunctor A n).obj K :=
  (singleHomologyIso X n).inv ≫ (Plus.homologyFunctor A n).map f

variable {K : Plus A}

theorem toHomology_zero : toHomology (0 : (Plus.singleFunctor A n).obj X ⟶ K) = 0 := by
  rw [toHomology, Functor.map_zero, comp_zero]

theorem toHomology_add (f g : (Plus.singleFunctor A n).obj X ⟶ K) :
    toHomology (f + g) = toHomology f + toHomology g := by
  rw [toHomology, Functor.map_add, Preadditive.comp_add, toHomology, toHomology]

theorem toHomology_comp (f : (Plus.singleFunctor A n).obj X ⟶ K) {K' : Plus A} (g : K ⟶ K') :
    toHomology (f ≫ g) = toHomology f ≫ (Plus.homologyFunctor A n).map g := by
  rw [toHomology, toHomology, Functor.map_comp, Category.assoc]

theorem toHomology_singleFunctor_map_comp (e : X' ⟶ X) (f : (Plus.singleFunctor A n).obj X ⟶ K) :
    toHomology ((Plus.singleFunctor A n).map e ≫ f) = e ≫ toHomology f := by
  rw [toHomology, toHomology, Functor.map_comp, reassoc_of% (singleHomologyIso_inv_naturality e)]

variable (n) in
/-- The cohomology of an object that a complex represents. -/
def homologyIso {M : CochainComplex A ℤ} (e : Q.obj M ≅ Plus.ι.obj K) :
    (Plus.homologyFunctor A n).obj K ≅ M.homology n :=
  ((homologyFunctor A n).mapIso e.symm ≪≫ homologyQIso n M :)

/-- The map that a cocycle gives. -/
theorem toHomology_eq {M : CochainComplex A ℤ} {z : X ⟶ M.X n} (hz : z ≫ M.d n (n + 1) = 0)
    {f : (Plus.singleFunctor A n).obj X ⟶ K} (e : Q.obj M ≅ Plus.ι.obj K)
    (hf : Plus.ι.map f = Q.map (cocycleHom hz) ≫ e.hom) :
    toHomology f = M.liftCycles z (n + 1) (by simp) hz ≫ M.homologyπ n ≫ (homologyIso n e).inv := by
  have h₂ : toHomology f = (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) n X).inv ≫
      (homologyQIso n ((HomologicalComplex.single A (.up ℤ) n).obj X)).inv ≫
        (homologyFunctor A n).map (Q.map (cocycleHom hz) ≫ e.hom) := by
    rw [← hf, ← Category.assoc]
    rfl
  rw [h₂, Functor.map_comp, reassoc_of% (homologyQIso_inv_naturality (cocycleHom hz)),
    reassoc_of% (homologyMap_cocycleHom hz)]
  rfl

/-- Up to an epimorphism, a map from an object that is zero in the cohomology is zero. -/
theorem exists_epi_map_comp_eq_zero {f : (Plus.singleFunctor A n).obj X ⟶ K}
    (hf : toHomology f = 0) :
    ∃ (X' : A) (e : X' ⟶ X), Epi e ∧ (Plus.singleFunctor A n).map e ≫ f = 0 := by
  let M : CochainComplex A ℤ := Q.objPreimage (Plus.ι.obj K)
  let i : Q.obj M ≅ Plus.ι.obj K := Q.objObjPreimageIso _
  let s := HomologicalComplex.single A (.up ℤ) n
  let f' : Q.obj (s.obj X) ⟶ Plus.ι.obj K := Plus.ι.map f
  obtain ⟨X', e, he, z, hz, h⟩ := exists_epi_Q_map_cocycleHom_eq (M := M) (f' ≫ i.inv)
  have h₀ : Q.map (s.map e) ≫ f' = Q.map (cocycleHom hz) ≫ i.hom := by
    rw [← h, Category.assoc, Category.assoc, i.inv_hom_id, Category.comp_id]
  have h₁ := toHomology_eq hz i ((Plus.ι.map_comp ((Plus.singleFunctor A n).map e) f).trans h₀)
  rw [toHomology_singleFunctor_map_comp, hf, comp_zero, ← Category.assoc] at h₁
  obtain ⟨X'', π, hπ, y, hy⟩ := (M.liftCycles_comp_homologyπ_eq_zero_iff_up_to_refinements
    (n - 1) n (n + 1) (by simp) (by simp) _ _).1 (zero_of_comp_mono _ h₁.symm)
  refine ⟨X'', π ≫ e, epi_comp _ _, Plus.ι.map_injective ?_⟩
  rw [Functor.map_zero]
  have h₂ : Q.map (s.map (π ≫ e)) ≫ f' = 0 := by
    rw [s.map_comp, Q.map_comp, Category.assoc, h₀, ← Category.assoc, ← Q.map_comp,
      single_map_comp_cocycleHom, Q_map_cocycleHom_eq_zero (by simp) y _ hy.symm, zero_comp]
  exact (Plus.ι.map_comp ((Plus.singleFunctor A n).map (π ≫ e)) f).trans h₂

/-- Up to an epimorphism, every map to the cohomology comes from a map to the complex. -/
theorem exists_epi_toHomology_eq (x : X ⟶ (Plus.homologyFunctor A n).obj K) :
    ∃ (X' : A) (e : X' ⟶ X) (f : (Plus.singleFunctor A n).obj X' ⟶ K),
      Epi e ∧ toHomology f = e ≫ x := by
  let M : CochainComplex A ℤ := Q.objPreimage (Plus.ι.obj K)
  let i : Q.obj M ≅ Plus.ι.obj K := Q.objObjPreimageIso _
  let s := HomologicalComplex.single A (.up ℤ) n
  obtain ⟨X', e, he, z, hz, h⟩ := M.eq_liftCycles_homologyπ_up_to_refinements
    (x ≫ (homologyIso n i).hom) (n + 1) (by simp)
  let f' : Q.obj (s.obj X') ⟶ Plus.ι.obj K := Q.map (cocycleHom hz) ≫ i.hom
  obtain ⟨f, hf⟩ := Plus.ι.map_surjective (X := (Plus.singleFunctor A n).obj X') (Y := K) f'
  refine ⟨X', e, f, he, ?_⟩
  rw [toHomology_eq hz i hf, ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

end FurtherNotions.WebsterWilliamson
