import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.Devissage
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Pushing along a map with cut-out sections

Let `π : W_dR ⟶ B` have universal arrows and let finitely many cut-out loci of `W` come with
sections of `π` to which crystals supported in them restrict faithfully, so that their push is
their restriction.  Then a crystal bounded at field points and acyclic outside all the loci has
its push bounded in the same degree, by dévissage along the loci.

## Main results

* `LanglandsTheory.fieldBound_push_of_sections`: the bound.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  DerivedGeometry InfinityCat InfinityFoundations

noncomputable section

namespace LanglandsTheory

open DerivedGeometry.Prestack Kashiwara

variable {k : Type u} [Field k] [CharZero k]

/-- The value of a left adjoint is the target of any universal arrow. -/
theorem nonempty_iso_of_isUniversalArrowTo {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D}
    {G : D ⥤ C} (adj : L ⊣ G) {M : C} {N : D} {η : M ⟶ G.obj N}
    (hη : G.IsUniversalArrowTo η) : Nonempty (L.obj M ≅ N) := by
  obtain ⟨j, hj⟩ := (hη (L.obj M)).2 (adj.unit.app M)
  have h : adj.unit.app M ≫ G.map ((adj.homEquiv M N).symm η) = η :=
    (adj.homEquiv_unit M N _).symm.trans ((adj.homEquiv M N).apply_symm_apply η)
  simp only at hj
  refine ⟨⟨(adj.homEquiv M N).symm η, j, (adj.homEquiv _ _).injective ?_, (hη N).1 ?_⟩⟩
  · rw [adj.homEquiv_unit, adj.homEquiv_unit, G.map_comp, reassoc_of% h, hj, G.map_id]
    exact (Category.comp_id _).symm
  · simp only
    rw [G.map_comp, reassoc_of% hj, h, G.map_id, Category.comp_id]

/-- Let `F` retract `G` and be bijective on the maps out of `M`.  Then it takes a universal arrow
from `M` to `G` to an isomorphism. -/
theorem isIso_map_of_isUniversalArrowTo {C D : Type*} [Category* C] [Category* D] {G : D ⥤ C}
    {F : C ⥤ D} (e : G ⋙ F = 𝟭 D) {M : C}
    (hM : ∀ X, Function.Bijective fun φ : M ⟶ X => F.map φ) {N : D} {η : M ⟶ G.obj N}
    (hη : G.IsUniversalArrowTo η) :
    IsIso (F.map η ≫ eqToHom (CategoryTheory.Functor.congr_obj e N)) := by
  obtain ⟨ψ, hψ⟩ := (hM (G.obj (F.obj M))).2
    (eqToHom (CategoryTheory.Functor.congr_obj e (F.obj M)).symm)
  obtain ⟨i, hi⟩ := (hη (F.obj M)).2 ψ
  simp only at hψ hi
  have hG : ∀ {A B : D} (g : A ⟶ B), F.map (G.map g) =
      eqToHom (CategoryTheory.Functor.congr_obj e A) ≫ g ≫
        eqToHom (CategoryTheory.Functor.congr_obj e B).symm :=
    fun g => CategoryTheory.Functor.congr_hom e g
  have h₁ : (F.map η ≫ eqToHom (CategoryTheory.Functor.congr_obj e N)) ≫ i = 𝟙 _ := by
    have h := congrArg F.map hi
    rw [F.map_comp, hG, hψ] at h
    simpa using congrArg (· ≫ eqToHom (CategoryTheory.Functor.congr_obj e (F.obj M))) h
  refine ⟨i, h₁, (hη N).1 ((hM _).1 ?_)⟩
  simp only [G.map_comp, ← Category.assoc, hi]
  simp [hG, hψ]

section Push

variable {W : ClassicalPrestack k} {B : Prestack k} (π : ClassicalPrestack.deRham W ⟶ B)

/-- The push of a sheaf that restricts faithfully to a section is its restriction. -/
theorem nonempty_iso_of_bijective_section (s : B ⟶ ClassicalPrestack.deRham W)
    (hs : s ≫ π = 𝟙 B)
    {M : qcohHo.obj (op (ClassicalPrestack.deRham W))}
    (hM : ∀ X, Function.Bijective fun φ : M ⟶ X => (sheafPullback s).map φ)
    {N : qcohHo.obj (op B)} {η : M ⟶ (sheafPullback π).obj N}
    (hη : (sheafPullback π).IsUniversalArrowTo η) :
    Nonempty (N ≅ (sheafPullback s).obj M) := by
  have e : sheafPullback π ⋙ sheafPullback s = 𝟭 _ := by
    rw [← sheafPullback_comp, hs, sheafPullback, op_id, qcohHo.map_id]
    rfl
  have := isIso_map_of_isUniversalArrowTo e hM hη
  exact ⟨(asIso ((sheafPullback s).map η ≫
    eqToHom (CategoryTheory.Functor.congr_obj e N))).symm⟩

/-- **A push keeps bounds across cut-out sections.**  Let a crystal bounded at field points have
no values outside finitely many cut-out loci with sections to which crystals
supported in them restrict faithfully.  Then its push is bounded in the same degree. -/
theorem fieldBound_push_of_sections
    (hπ : ∀ M : qcohHo.obj (op (ClassicalPrestack.deRham W)), ∃ (N : qcohHo.obj (op B))
      (η : M ⟶ (sheafPullback π).obj N), (sheafPullback π).IsUniversalArrowTo η)
    {n : ℕ} (S O : Fin n → Set W.obj) (h : ∀ i, CutOut W (S i) (O i))
    (s : Fin n → (B ⟶ ClassicalPrestack.deRham W)) (hs : ∀ i, s i ≫ π = 𝟙 B)
    (hbij : ∀ i, ∀ M : qcohHo.obj (op (ClassicalPrestack.deRham W)),
      (∀ y, ClassicalPrestack.classicalPointAt y ∈ O i → ∀ (d : ℤ) a,
        ((valueTuple (ClassicalPrestack.deRham W) M.as.as y).obj
          a).toDGModule.HomologyVanishes d) →
        ∀ X, Function.Bijective fun φ : M ⟶ X => (sheafPullback (s i)).map φ)
    {m : ℤ} {M : qcohHo.obj (op (ClassicalPrestack.deRham W))}
    (hm : fieldBound (ClassicalPrestack.deRham W) m M)
    (hM : ∀ p, (∀ i, ClassicalPrestack.classicalPointAt p ∈ O i) → ∀ (d : ℤ) a,
      ((valueTuple (ClassicalPrestack.deRham W) M.as.as p).obj a).toDGModule.HomologyVanishes d)
    {N : qcohHo.obj (op B)} (η : M ⟶ (sheafPullback π).obj N)
    (hη : (sheafPullback π).IsUniversalArrowTo η) : fieldBound B m N := by
  obtain ⟨hshift, hpre, hzero, hadd, htri, _, -, hexact, -, -, hψ⟩ :=
    exists_triangulated_qcohHo (k := k)
  have := CategoryTheory.Functor.IsUniversalArrowTo.isRightAdjoint hπ
  let L := (sheafPullback π).leftAdjoint
  let adj : L ⊣ sheafPullback π := Adjunction.ofIsRightAdjoint _
  let _ : L.CommShift ℤ := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := hexact π
  have hL : L.IsTriangulated := adj.isTriangulated_leftAdjoint
  have huniv : ∀ {M : qcohHo.obj (op (ClassicalPrestack.deRham W))} {N : qcohHo.obj (op B)}
      {η : M ⟶ (sheafPullback π).obj N}, (sheafPullback π).IsUniversalArrowTo η →
      ∀ {m : ℤ}, fieldBound B m (L.obj M) ↔ fieldBound B m N := fun {_ _ _} hη {m} =>
    let ⟨i⟩ := nonempty_iso_of_isUniversalArrowTo adj hη
    (fieldBound B m).prop_iff_of_iso i
  refine (huniv hη).1 ?_
  clear hη η N
  let _ : ∀ T : Prestack k, HasShift (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := hshift
  let _ : ∀ T : Prestack k, Preadditive (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) := hpre
  have : ∀ T : Prestack k, HasZeroObject (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) := hzero
  have : ∀ (T : Prestack k) (n : ℤ),
      (shiftFunctor (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) n).Additive := hadd
  let _ : ∀ T : Prestack k, Pretriangulated (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) := htri
  obtain ⟨φW, hdistW⟩ := hψ (ClassicalPrestack.deRham W)
  obtain ⟨φB, hdistB⟩ := hψ B
  refine CutOut.devissage (𝟙 (ClassicalPrestack.deRham W)) φW hdistW
    (fun N => fieldBound B m (L.obj N))
    (fun Z hZ => fieldBound_iff_isZero φB |>.2 fun R p hp hR j _ => ?_)
    (fun T hT h₁ h₃ => fieldBound.ext₂ φB hdistB (L.map_distinguished T hT) h₁ h₃)
    n (fun i => if hi : i < n then S ⟨i, hi⟩ else Set.univ)
    (fun i => if hi : i < n then O ⟨i, hi⟩ else Set.univ)
    (fun i hi => by simpa only [dif_pos hi] using h ⟨i, hi⟩) (fun _ => m) M
    (fun y hy d => hM y (fun i => by
      have := hy i.1 i.2
      rw [dif_pos i.2] at this
      exact this) d)
    (fun _ _ R p hp hR _ _ d hd => hm R p hp hR d hd) fun i hi N hN hzero _ => ?_
  · have := isHomological_valueHomology hp φB (isStableCategory_qcoh B) hdistB
    exact (valueHomologyGroup hp).map_isZero ((shiftFunctor _ j).map_isZero (L.map_isZero hZ))
  · obtain ⟨N₁, η₁, hη₁⟩ := hπ N
    obtain ⟨e⟩ := nonempty_iso_of_bijective_section π (s ⟨i, hi⟩) (hs ⟨i, hi⟩)
      (hbij ⟨i, hi⟩ N fun y hy d => hzero y (by rw [dif_pos hi]; exact hy) d) hη₁
    exact (huniv hη₁).2
      ((fieldBound B m).prop_of_iso e.symm (fieldBound_sheafPullback (s ⟨i, hi⟩) hN))

end Push

end LanglandsTheory

end
