/-
Lines inside one region are the multimodules of its category.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.GradedPairs
import Canon.Lemmas.FurtherTheory.RTDefect.MultimoduleMap
import Canon.Lemmas.FurtherTheory.RTDefect.RegionLine
import Canon.Lemmas.TensorCat.Equivalence.Ribbon

/-!
# Multimodules of one region

The product of a single region is the category of the region.  So every wall inside the region is an
algebra of this category, and the lines are the cyclic multimodules over these algebras.

* `FurtherTheory.RTDefect.exists_regionAlgebra`
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect

noncomputable section

universe v

namespace FurtherTheory.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] [∀ i, RightRigidCategory (C i)]

attribute [local instance] regionPivotal

/-- A ribbon region. -/
abbrev regionCat (r : ι) (h : IsRibbon (θ r)) : LinearRibbonCat k where
  Obj := C r
  twist := θ r
  isRibbon := h

open scoped CategoryTheory.Obj in
attribute [local instance] FrobeniusObj.map Functor.obj.instComonObj in
/-- Every wall inside the region `r` is a Δ-separable symmetric Frobenius algebra of its category,
and the objects of lines at given walls are those of the cyclic multimodules over these algebras. -/
theorem exists_regionAlgebra {S : Finset ι} {r : ι} (hS : S = {r}) (hr : r ∈ S)
    (hE : IsRibbon (regionProduct E S).twist) (h : IsRibbon (θ r))
    [Limits.HasFiniteBiproducts (C r)] :
    letI := twistPivotal (θ r) h.1
    ∃ A : WallAmong P S → DefectTQFT.SymmetricFrobeniusAlgebra (C r),
      (∀ w, Nonempty ((regionFunctor E S hr).mapMon.obj ⟨(A w).obj⟩ ≅ ⟨(w.algebra E hE).obj⟩)) ∧
      ∀ {n : ℕ} (list : Fin n → WallAmong P S × ℤˣ) (X : C r),
        (∃ N : WallMultimodule S hE list, Nonempty ((regionFunctor E S hr).obj X ≅ N.obj)) ↔
          ∃ M : CyclicMultimodule (regionCat (k := k) r h)
            (fun w : WallAmong P S => ⟨(A w).obj⟩) list, Nonempty (X ≅ M.obj) := by
  let B : LinearRibbonCat k := regionCat r h
  let B' : LinearRibbonCat k := regionRibbon E S hE
  let F : B.Obj ⥤ B'.Obj := regionFunctor E S hr
  let hFb : F.Braided := factorFunctorBraided E S.toList.get _ _
  have hb := bijective_regionFunctor_map (E := E) hS hr
  have : F.Full := ⟨fun f => (hb _ _).2 f⟩
  have : F.Faithful := ⟨fun h => (hb _ _).1 h⟩
  have : F.EssSurj := ⟨fun Z => exists_regionFunctor_iso (E := E) hS hr Z⟩
  have : F.IsEquivalence := {}
  let e : B.Obj ≌ B'.Obj := F.asEquivalence
  let _ : e.functor.Braided := hFb
  let _ : e.inverse.Braided := inverseBraided e
  have : e.IsMonoidal := isMonoidal_inverseMonoidal e
  have hF : PreservesTwist e.functor B.twist B'.twist := fun X =>
    (twist_factorFunctor E _ _ _ X).symm
  have hG : PreservesTwist e.inverse B'.twist B.twist := hF.inverse e
  let _ := twistPivotal (θ r) h.1
  refine ⟨fun w =>
    { obj := e.inverse.obj (w.algebra E hE).obj
      frobenius := FrobeniusObj.map e.inverse (w.algebra E hE).obj
      isDeltaSeparableSymmetric := ?_ }, fun w => ⟨?_⟩, fun list X => ?_⟩
  · obtain ⟨h₁, h₂⟩ := (DefectTQFT.isDeltaSeparableSymmetric_iff hE (w.algebra E hE).obj).1
      (w.algebra E hE).isDeltaSeparableSymmetric
    exact isDeltaSeparableSymmetric_image e.inverse B'.twist h (w.algebra E hE).obj
      (hG _).symm h₁ h₂
  · exact e.mapMon.counitIso.app ⟨(w.algebra E hE).obj⟩
  · exact exists_multimodule_iff e hF (fun w : WallAmong P S => ⟨(w.algebra E hE).obj⟩) list X

omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)]
  [∀ i, RightRigidCategory (C i)] in
/-- The lines with given walls inside the region `r` are the multimodules over these walls. -/
theorem exists_line_iff_exists_multimodule (r : ι) (hE : IsRibbon (regionProduct E {r}).twist)
    {n : ℕ} (list : Fin n → WallAmong P {r} × ℤˣ) (X : C r) :
    (∃ (x : LineLabel P E) (hn : x.size = n), HasObject x X ∧
      ∀ i, (x.wall i).1 = (list (i.cast hn)).1.1 ∧ x.sign i = (list (i.cast hn)).2) ↔
    ∃ N : WallMultimodule {r} hE list,
      Nonempty ((regionFunctor E {r} (Finset.mem_singleton_self r)).obj X ≅ N.obj) := by
  classical
  constructor
  · rintro ⟨x, rfl, ⟨hm, e⟩, hw⟩
    have key : ∀ (S : Finset ι) (_ : S = {r}) (wall : Fin x.size → WallAmong P S)
        (_ : ∀ i, (wall i).1 = (list i).1.1 ∧ x.sign i = (list i).2) (h : IsRibbon _)
        (N : WallMultimodule S h fun i => (wall i, x.sign i)) (hm : r ∈ S)
        (_ : Nonempty ((regionFunctor E S hm).obj X ≅ N.obj)),
        ∃ N' : WallMultimodule {r} hE list,
          Nonempty ((regionFunctor E {r} (Finset.mem_singleton_self r)).obj X ≅ N'.obj) := by
      rintro _ rfl wall hw h N hm e
      obtain rfl : list = fun i => (wall i, x.sign i) := funext fun i =>
        Prod.ext (Subtype.ext (hw i).1.symm) (hw i).2.symm
      exact ⟨N, e⟩
    refine key _ ?_ x.wall hw x.isRibbon x.multimodule hm e
    have h₁ : ∀ i : Fin x.size, x.region i.castSucc = r := fun i => by
      have hs := x.source_wall i
      have ht := x.target_wall i
      rw [(hw i).1] at hs ht
      split at hs
      · exact hs.symm.trans (Finset.mem_singleton.1 (list i).1.2.1)
      · rename_i hc
        rw [if_neg hc] at ht
        exact ht.symm.trans (Finset.mem_singleton.1 (list i).1.2.2)
    have h₂ : x.region 0 = r := by
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hm
      exact Fin.lastCases (motive := fun b => x.region b = r → x.region 0 = r)
        (fun hb => x.region_last.symm.trans hb) (fun i _ => h₁ ⟨0, i.pos⟩) b hb
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hm, fun j hj => ?_⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hj
    exact Fin.lastCases (x.region_last.trans h₂) h₁ a
  · rintro ⟨N, e⟩
    obtain ⟨x, hn, -, hX, hw⟩ := exists_line_on (P := P) (E := E) (fun _ : Fin (n + 1) => r) rfl
      (fun i => (list i).2) (Finset.image_const Finset.univ_nonempty r) (fun i => (list i).1)
      (fun i => Finset.mem_singleton.1 (list i).1.2.1)
      (fun i => Finset.mem_singleton.1 (list i).1.2.2) hE N
    exact ⟨x, hn, (hX r X).2 ⟨_, e⟩, hw⟩

end FurtherTheory.RTDefect

end
