import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafPointHomology
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.CanonicalScalars
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.FrameClasses
import Mathlib.Algebra.Algebra.Rat

/-!
# The homology of a sheaf with the classes of a representation at frames

A sheaf with the classes of a representation at the frames of dg points has at each frame classes
in the homology of degree zero of its value there, a basis over the homology of the algebra in a
basis of the vectors, moved by the changes of frames and by the maps of dg points.  Two sheaves
with the classes of one representation therefore have the same homology of degree zero, naturally,
along frames natural in a diagram.

## Main results

* `LanglandsTheory.exists_frameClasses`: the classes;
* `LanglandsTheory.exists_equiv_sheafHomology`: the comparison along a diagram.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry CommDGAlgCat
  LanglandsStatement
open scoped TensorProduct
open SSet.Truncated (HomotopyCategory)
open SSet.Truncated.HomotopyCategory (homMk)

namespace LanglandsTheory

/-- The classes of free generators are a basis of the homology of degree zero. -/
theorem bijective_sum_smul_class {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {m : ℕ}
    {N : DGModule R.obj} {w : Fin m → N.cycles 0} (hw : IsFreelyGenerated (R := R) N w) :
    Function.Bijective fun r : Fin m → R.zeroHomology =>
      ∑ i, r i • (QuotientAddGroup.mk (w i) : N.homology 0) := by
  have hsum : ∀ a : Fin m → CommDGAlgCat.zeroCycles R,
      ∑ i, toZeroHomology R (a i) • (QuotientAddGroup.mk (w i) : N.homology 0) =
        QuotientAddGroup.mk (∑ i, DGModule.cyclesMul N (w i) (zero_add 0)
          ⟨(a i).1, (a i).2.1, (a i).2.2⟩) := fun a =>
    (Finset.sum_congr rfl fun i _ => rfl).trans
      (map_sum (QuotientAddGroup.mk' ((N.boundaries 0).addSubgroupOf (N.cycles 0))) _
        Finset.univ).symm
  refine ⟨fun r r' e => funext fun i => ?_, fun c => ?_⟩
  · choose a ha using fun i => Ideal.Quotient.mk_surjective (r i)
    choose a' ha' using fun i => Ideal.Quotient.mk_surjective (r' i)
    have h : ∑ i, (a i - a' i).1 • (w i).1 ∈ N.boundaries 0 := by
      have h₁ := (mk_eq_mk_iff_sub_mem_boundaries N _ _).1
        (((hsum a).symm.trans (Finset.sum_congr rfl fun i _ =>
          congrArg (· • _) (ha i))).trans (e.trans ((Finset.sum_congr rfl fun i _ =>
            congrArg (· • _) (ha' i).symm).trans (hsum a'))))
      rw [AddSubgroup.val_finsetSum, AddSubgroup.val_finsetSum, ← Finset.sum_sub_distrib] at h₁
      simp only [AddSubgroupClass.coe_sub, sub_smul]
      exact h₁
    obtain ⟨b, hb, hd⟩ := (hw 0).2 (fun i => (a i - a' i).1)
      (fun i => ⟨(a i - a' i).2.1, (a i - a' i).2.2⟩) h i
    rw [← ha i, ← ha' i]
    exact Ideal.Quotient.eq.2 ⟨b, by simpa using hb, hd⟩
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨r, hr, hb⟩ := (hw 0).1 z.1 z.2
    refine ⟨fun i => toZeroHomology R ⟨r i, (hr i).1, (hr i).2⟩, (hsum _).trans ?_⟩
    refine (mk_eq_mk_iff_sub_mem_boundaries N _ _).2 ?_
    rw [AddSubgroup.val_finsetSum]
    exact hb

/-- Classes linear in a vector that are bases of two modules, in one basis of the vectors, give
a semilinear bijection taking the one classes to the others. -/
theorem exists_semilinearEquiv_of_bases {k : Type u} [CommRing k] {A A' : Type u} [CommRing A]
    [CommRing A'] [Algebra k A] [Algebra k A'] (ρ : A ≃ₐ[k] A') {N N' W : Type u} [AddCommGroup N]
    [Module A N] [AddCommGroup N'] [Module A' N'] [AddCommGroup W] [Module k W] {d : ℕ}
    (b : Module.Basis (Fin d) k W) {φ : W →+ N} {φ' : W →+ N'}
    (hφ : ∀ (a : k) v, φ (a • v) = algebraMap k A a • φ v)
    (hφ' : ∀ (a : k) v, φ' (a • v) = algebraMap k A' a • φ' v)
    (h : Function.Bijective fun r : Fin d → A => ∑ i, r i • φ (b i))
    (h' : Function.Bijective fun r : Fin d → A' => ∑ i, r i • φ' (b i)) :
    ∃ γ : N ≃+ N', (∀ r c, γ (r • c) = ρ r • γ c) ∧ ∀ v, γ (φ v) = φ' v := by
  let T : (Fin d → A) →+ N := AddMonoidHom.mk' (fun r => ∑ i, r i • φ (b i)) fun r s => by
    simp [add_smul, Finset.sum_add_distrib]
  let T' : (Fin d → A') →+ N' := AddMonoidHom.mk' (fun r => ∑ i, r i • φ' (b i)) fun r s => by
    simp [add_smul, Finset.sum_add_distrib]
  let γ : N ≃+ N' := ((AddEquiv.ofBijective T h).symm.trans
    (AddEquiv.piCongrRight fun _ => ρ.toAddEquiv)).trans (AddEquiv.ofBijective T' h')
  have hγ : ∀ r, γ (T r) = T' fun i => ρ (r i) := fun r => by
    change T' (fun i => ρ ((AddEquiv.ofBijective T h).symm (T r) i)) = _
    rw [show (AddEquiv.ofBijective T h).symm (T r) = r from
      (AddEquiv.ofBijective T h).symm_apply_apply r]
  refine ⟨γ, fun r c => ?_, fun v => ?_⟩
  · obtain ⟨s, rfl⟩ := h.2 c
    refine (congrArg γ (Finset.smul_sum.trans
      (Finset.sum_congr rfl fun i _ => smul_smul r (s i) _))).trans ((hγ fun i => r * s i).trans ?_)
    refine Eq.trans ?_ (congrArg (ρ r • ·) (hγ s)).symm
    simp [T', Finset.smul_sum, mul_smul]
  · have e : φ v = T fun i => algebraMap k A (b.repr v i) := by
      conv_lhs => rw [← b.sum_repr v, map_sum]
      simp [T, hφ]
    rw [e, hγ]
    conv_rhs => rw [← b.sum_repr v, map_sum]
    simp [T', hφ']

/-- A semilinear map that takes the one classes to the others commutes with extensions of
scalars. -/
theorem map_scalarExtension_of_semilinear {k : Type u} [Field k] {R A A' N N' W : Type u}
    [CommRing R] [Algebra k R] [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
    [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A' N'] [AddCommGroup W] [Module k W]
    {F : Type*} [FunLike F N N'] [AddMonoidHomClass F N N'] {γ : F} {ρ : A → A'}
    (hγ : ∀ r c, γ (r • c) = ρ r • γ c) {c : R →ₐ[k] A}
    {c' : R →ₐ[k] A'} (hc : ∀ r, ρ (c r) = c' r) {φ : W →+ N} {φ' : W →+ N'}
    (hφ : ∀ (a : k) v, φ (a • v) = algebraMap k A a • φ v)
    (hφ' : ∀ (a : k) v, φ' (a • v) = algebraMap k A' a • φ' v) (h : ∀ v, γ (φ v) = φ' v)
    (t : R ⊗[k] W) : γ (scalarExtension c φ hφ t) = scalarExtension c' φ' hφ' t := by
  induction t with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul r v => exact (hγ (c r) (φ v)).trans (congrArg₂ (· • ·) (hc r) (h v))

/-- Semilinear bijections that commute with semilinear maps on the classes of a basis commute
with them. -/
theorem semilinear_comm_of_basis {A A' B B' N N' P P' : Type u} [CommRing A] [CommRing A']
    [CommRing B] [CommRing B'] [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A' N']
    [AddCommGroup P] [Module B P] [AddCommGroup P'] [Module B' P'] {φ : A →+* B} {φ' : A' →+* B'}
    (f : N →ₛₗ[φ] P) (f' : N' →ₛₗ[φ'] P') {ρ : A → A'} {σ : B → B'} {γ : N ≃+ N'} {δ : P ≃+ P'}
    (hγ : ∀ r c, γ (r • c) = ρ r • γ c) (hδ : ∀ r c, δ (r • c) = σ r • δ c)
    (hρ : ∀ r, σ (φ r) = φ' (ρ r)) {d : ℕ} {c : Fin d → N}
    (hc : Function.Surjective fun r : Fin d → A => ∑ i, r i • c i)
    (h : ∀ i, δ (f (c i)) = f' (γ (c i))) (x : N) : δ (f x) = f' (γ x) := by
  obtain ⟨r, rfl⟩ := hc x
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hγ, f.map_smulₛₗ, f'.map_smulₛₗ, hδ, h, hρ]

/-- A freely generated module has no homology where its algebra has none. -/
theorem homologyVanishes_of_isFreelyGenerated {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
    {m : ℕ} {N : DGModule R.obj} {w : Fin m → N.cycles 0}
    (hw : IsFreelyGenerated (R := R) N w) (q : ℤ)
    (hR : ∀ r ∈ R.obj.deg q, R.obj.d r = 0 → ∃ b ∈ R.obj.deg (q + 1), R.obj.d b = r) :
    N.HomologyVanishes q := by
  intro z hz
  obtain ⟨r, hr, hb⟩ := (hw q).1 z hz
  choose b hb' hdb using fun i => hR (r i) (hr i).1 (hr i).2
  have h : ∀ i, r i • (w i).1 ∈ N.boundaries q := fun i => by
    refine AddSubgroup.mem_map.2 ⟨b i • (w i).1, ?_, ?_⟩
    · exact (add_zero (q + 1)) ▸ N.smul_mem (hb' i) (w i).2.1
    · rw [N.d_smul (w i).1 (hb' i), hdb, show N.d (w i).1 = 0 from (w i).2.2]
      simp
  exact (sub_sub_cancel (∑ i, r i • (w i).1) z) ▸ sub_mem (sum_mem fun i _ => h i) hb

section Pairs

variable {k : Type u} [CommRing k] {X Y : SemifreePair k} {M : SemifreeTuple k}

/-- The scalars of a pair are those at level zero. -/
theorem bijective_pairRing (h : X.tuple = M) : Function.Bijective (pairRing h) := by
  subst h
  exact zeroHomologyMap_constIncl_bijective X.alg.1

/-- The classes of a pair are those at level zero. -/
theorem bijective_pairClass (h : X.tuple = M) (j : Fin M.index.card) :
    Function.Bijective (pairClass h j) := by
  subst h
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact SemifreePair.homologyMapAlong_toLevel_bijective X.module 0

/-- The classes of a pair with free generators at level zero are a basis. -/
theorem bijective_sum_smul_pairClass (h : X.tuple = M) {j : Fin M.index.card} {m : ℕ}
    {x : Fin m → (levelModule M j).cycles 0} {c : Fin m → X.module.toDGModule.homology 0}
    (hx : ∀ i, QuotientAddGroup.mk (x i) = pairClass h j (c i))
    (hfree : IsFreelyGenerated (R := (tensorForms M.alg.1).obj (op ⦋0⦌)) (levelModule M j) x) :
    Function.Bijective fun r : Fin m → X.alg.1.zeroHomology => ∑ i, r i • c i := by
  refine (Function.Bijective.of_comp_iff' (bijective_pairClass h j) _).1 ?_
  have e : pairClass h j ∘ (fun r : Fin m → X.alg.1.zeroHomology => ∑ i, r i • c i) =
      (fun r : Fin m → _ => ∑ i, r i • (QuotientAddGroup.mk (x i) :
        (levelModule M j).homology 0)) ∘ fun r i => pairRing h (r i) := funext fun r => by
    simp only [Function.comp_apply, map_sum, pairClass_smul, hx]
  rw [e]
  exact (bijective_sum_smul_class hfree).comp (Function.Bijective.comp_left (bijective_pairRing h))

/-- Classes are moved by a map of pairs when at level zero of its edge their cycles differ by a
boundary. -/
theorem pushClass_eq_of_single_sub_mem {f : X ⟶ Y} {S : (moduleFamily k) _⦋1⦌}
    (hS : SemifreePair.edge f = S) (hX : X.tuple = tupleOf ((moduleFamily k).δ 1 S))
    (hY : Y.tuple = tupleOf ((moduleFamily k).δ 0 S))
    {c : X.module.toDGModule.homology 0} {c' : Y.module.toDGModule.homology 0}
    (H : ∀ (i : Fin (tupleOf ((moduleFamily k).δ 1 S)).index.card)
      (j : Fin (tupleOf ((moduleFamily k).δ 0 S)).index.card),
      ((moduleEdgeMap S).indexHom i = some j) →
      ∀ (x : (levelModule _ i).cycles 0) (x' : (levelModule _ j).cycles 0),
        QuotientAddGroup.mk x = pairClass hX i c → QuotientAddGroup.mk x' = pairClass hY j c' →
          ((moduleEdgeMap S).maps j).single i 0 x.1 x.2.1 - x'.1 ∈
            (levelModule _ j).boundaries 0) :
    pairPushClass f c = c' := by
  subst hS
  let i₀ : Fin (tupleOf ((moduleFamily k).δ 1 (SemifreePair.edge f))).index.card := (0 : Fin 1)
  let j₀ : Fin (tupleOf ((moduleFamily k).δ 0 (SemifreePair.edge f))).index.card := (0 : Fin 1)
  have hij : (moduleEdgeMap (SemifreePair.edge f)).indexHom i₀ = some j₀ := by
    rw [moduleEdgeMap_pairEdge, tupleExtension_indexHom]
    exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (pairClass hX i₀ c)
  obtain ⟨x', hx'⟩ := QuotientAddGroup.mk_surjective (pairClass hY j₀ c')
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective
    (pairClass hY j₀ (pairPushClass f c))
  refine (bijective_pairClass hY j₀).1 (hz.symm.trans (Eq.trans ?_ hx'))
  refine (mk_eq_mk_iff_sub_mem_boundaries _ _ _).2 ?_
  have h := sub_mem (H i₀ j₀ hij x x' hx hx') (single_sub_mem_boundaries rfl hX hY hx hz)
  rwa [sub_sub_sub_cancel_left] at h

end Pairs

variable {k : Type u} [Field k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ}
  {Y : Prestack k} {η : powerClassifying k H n ⟶ Y.obj}

/-- The scalars of a frame, in the homology of the algebra of the value of a sheaf. -/
abbrev pointScalars (E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : TorsorFrame η y) :
    e.torsor.base →ₐ[k] (Prestack.sheafPair E y).alg.1.zeroHomology :=
  (canonicalScalars η e.torsor ≫ pointMap (animatedAlgebras.piZero k) Y.proj e.edge ≫
    (Prestack.sheafPointRing E y).hom).hom

/-- For two sheaves the scalars of a frame are the same elements. -/
theorem pointScalars_heq (E E' : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : TorsorFrame η y) (r : e.torsor.base) :
    pointScalars E e r ≍ pointScalars E' e r :=
  (Prestack.sheafPointRing_hom_heq E y _).trans (Prestack.sheafPointRing_hom_heq E' y _).symm

/-- Classes of the values of a sheaf are moved along a map of dg points when at level zero of
the edge of its value their cycles differ by a boundary. -/
theorem pushClass_sheafEdge_eq (E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (ε : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋1⦌)
    {c₁ : (Prestack.sheafPair E ((Prestack.dgPoints Y : SSet.{u + 1}).δ 1
      ε)).module.toDGModule.homology 0}
    {c₀ : (Prestack.sheafPair E ((Prestack.dgPoints Y : SSet.{u + 1}).δ 0
      ε)).module.toDGModule.homology 0}
    (H : let S := (Prestack.sectionMap Y E).app _ ε
      ∀ (hX : (Prestack.sheafPair E ((Prestack.dgPoints Y : SSet.{u + 1}).δ 1 ε)).tuple =
          tupleOf ((moduleFamily k).δ 1 S))
        (hY : (Prestack.sheafPair E ((Prestack.dgPoints Y : SSet.{u + 1}).δ 0 ε)).tuple =
          tupleOf ((moduleFamily k).δ 0 S))
        (_ : tupleOf ((Prestack.sectionMap Y E).app _
            ((Prestack.dgPoints Y : SSet.{u + 1}).δ 1 ε)) = tupleOf ((moduleFamily k).δ 1 S))
        (_ : tupleOf ((Prestack.sectionMap Y E).app _
            ((Prestack.dgPoints Y : SSet.{u + 1}).δ 0 ε)) = tupleOf ((moduleFamily k).δ 0 S))
        (i : Fin (tupleOf ((moduleFamily k).δ 1 S)).index.card)
        (j : Fin (tupleOf ((moduleFamily k).δ 0 S)).index.card),
        ((moduleEdgeMap S).indexHom i = some j) →
        ∀ (x : (levelModule _ i).cycles 0) (x' : (levelModule _ j).cycles 0),
          QuotientAddGroup.mk x = pairClass hX i c₁ → QuotientAddGroup.mk x' = pairClass hY j c₀ →
            ((moduleEdgeMap S).maps j).single i 0 x.1 x.2.1 - x'.1 ∈
              (levelModule _ j).boundaries 0) :
    pairPushClass (Prestack.sheafEdge E
      (SSet.Edge.mk ε rfl rfl : SSet.Edge (X := (Prestack.dgPoints Y : SSet.{u + 1}))
        ((Prestack.dgPoints Y : SSet.{u + 1}).δ 1 ε)
        ((Prestack.dgPoints Y : SSet.{u + 1}).δ 0 ε))) c₁ = c₀ := by
  have hM : ∀ y, tupleOf ((Prestack.sectionMap Y E).app _ y) = (Prestack.sheafPair E y).tuple :=
    fun y => (Prestack.tupleOf_sectionMap E y).trans (Prestack.tuple_sheafPair E y).symm
  have h₁ := congrArg tupleOf (δ_naturality_apply (Prestack.sectionMap Y E) 1 ε)
  have h₀ := congrArg tupleOf (δ_naturality_apply (Prestack.sectionMap Y E) 0 ε)
  exact pushClass_eq_of_single_sub_mem (SemifreePair.edge_edgeMap _)
    ((hM _).symm.trans h₁) ((hM _).symm.trans h₀)
    fun i j hij x x' hx hx' => H _ _ h₁ h₀ i j hij x x' hx hx'

/-- Values at level zero of every tuple of a sheaf are those of classes at its pairs. -/
theorem exists_pairValues (E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) {W : Type u} [AddCommGroup W]
    (Φ : ∀ (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) (M : SemifreeTuple k)
      (_ : tupleOf ((Prestack.sectionMap Y E).app _ y) = M) (j : Fin M.index.card)
      (_ : TorsorFrame η y), W →+ (levelModule M j).homology 0) :
    ∃ cls : ∀ (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) (_ : TorsorFrame η y),
        W →+ (Prestack.sheafPair E y).module.toDGModule.homology 0,
      ∀ (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) (M : SemifreeTuple k)
        (h : (Prestack.sheafPair E y).tuple = M)
        (hy : tupleOf ((Prestack.sectionMap Y E).app _ y) = M) (i : Fin M.index.card)
        (e : TorsorFrame η y) (v : W), pairClass h i (cls y e v) = Φ y M hy i e v := by
  let L : ∀ y, (Prestack.sheafPair E y).module.toDGModule.homology 0 ≃+
      (levelModule (Prestack.sheafPair E y).tuple (0 : Fin 1)).homology 0 := fun y =>
    AddEquiv.ofBijective (pairClass rfl (0 : Fin 1)) (bijective_pairClass rfl (0 : Fin 1))
  refine ⟨fun y e => (L y).symm.toAddMonoidHom.comp (Φ y _
    ((Prestack.tupleOf_sectionMap E y).trans (Prestack.tuple_sheafPair E y).symm) (0 : Fin 1) e),
    fun y _ h hy i e v => ?_⟩
  subst h
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact (L y).apply_symm_apply _

/-- The homology of the algebras of the values of two sheaves at a dg point, identified. -/
def sheafRingEquiv (E E' : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.sheafPair E y).alg.1.zeroHomology ≃ₐ[k]
      (Prestack.sheafPair E' y).alg.1.zeroHomology :=
  CommAlgCat.algEquivOfIso ((Prestack.sheafPointRing E y).symm ≪≫ Prestack.sheafPointRing E' y)

/-- The identification is through the ring of the point. -/
theorem sheafRingEquiv_apply_sheafPointRing (E E' : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (x : pointRing (animatedAlgebras.piZero k) Y.proj ((Prestack.dgPoints.point Y).app _ y)) :
    sheafRingEquiv E E' y ((Prestack.sheafPointRing E y).hom.hom x) =
      (Prestack.sheafPointRing E' y).hom.hom x :=
  congrArg (Prestack.sheafPointRing E' y).hom.hom
    (ConcreteCategory.congr_hom (Prestack.sheafPointRing E y).hom_inv_id x)

/-- It keeps the elements. -/
theorem heq_sheafRingEquiv (E E' : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (r : (Prestack.sheafPair E y).alg.1.zeroHomology) : r ≍ sheafRingEquiv E E' y r := by
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Prestack.sheafPointRing E y).hom).2 r
  exact ((Prestack.sheafPointRing_hom_heq E y x).trans
    (Prestack.sheafPointRing_hom_heq E' y x).symm).trans
      (heq_of_eq (sheafRingEquiv_apply_sheafPointRing E E' y x).symm)

/-- It commutes with the maps of dg points. -/
theorem sheafRingEquiv_sheafEdge (E E' : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {y y' : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (ε : SSet.Edge y y')
    (r : (Prestack.sheafPair E y).alg.1.zeroHomology) :
    sheafRingEquiv E E' y'
        (CommDGAlgCat.zeroHomologyMap (SemifreePair.algMap (Prestack.sheafEdge E ε)) r) =
      CommDGAlgCat.zeroHomologyMap (SemifreePair.algMap (Prestack.sheafEdge E' ε))
        (sheafRingEquiv E E' y r) := by
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Prestack.sheafPointRing E y).hom).2 r
  have key : ∀ {A A' B : CommAlgCat.{u} k} {B' : Type u} [CommRing B'] [Algebra k B']
      {p : A ⟶ A'} {h : A ⟶ B} {h' : A' ⟶ CommAlgCat.of k B'} {z : B →ₐ[k] B'},
      p ≫ h' = h ≫ CommAlgCat.ofHom z → ∀ x, h'.hom (p.hom x) = z (h.hom x) :=
    fun e x => ConcreteCategory.congr_hom e x
  refine (congrArg (sheafRingEquiv E E' y')
    (key (Prestack.sheafPointRing_naturality E ε) x).symm).trans ?_
  refine (sheafRingEquiv_apply_sheafPointRing E E' y' _).trans ?_
  refine (key (Prestack.sheafPointRing_naturality E' ε) x).trans ?_
  exact congrArg (CommDGAlgCat.zeroHomologyMap (SemifreePair.algMap (Prestack.sheafEdge E' ε)))
    (sheafRingEquiv_apply_sheafPointRing E E' y x).symm

/-- The rings of the values of two sheaves are identified, keeping the elements, naturally in the
dg point. -/
theorem exists_sheafRingEquiv (E E' : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ φ : ∀ y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌,
        (Prestack.sheafPair E y).alg.1.zeroHomology ≃ₐ[k]
          (Prestack.sheafPair E' y).alg.1.zeroHomology,
      (∀ y r, r ≍ φ y r) ∧
      ∀ {y y' : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (ε : SSet.Edge y y') r,
        φ y' (CommDGAlgCat.zeroHomologyMap (SemifreePair.algMap (Prestack.sheafEdge E ε)) r) =
          CommDGAlgCat.zeroHomologyMap (SemifreePair.algMap (Prestack.sheafEdge E' ε)) (φ y r) :=
  ⟨sheafRingEquiv E E', heq_sheafRingEquiv E E', fun ε r => sheafRingEquiv_sheafEdge E E' ε r⟩

/-- **Classes of a representation at frames are classes of the values**, a basis in a basis of the
vectors, moved by changes of frames and by maps of dg points. -/
theorem exists_frameClasses {V : PowerRepresentation k H n}
    {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌} (hE : HasFrameClasses η V E) :
    ∃ (cls : ∀ (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) (_ : TorsorFrame η y),
        V.carrier →+ (Prestack.sheafPair E y).module.toDGModule.homology 0)
      (hcls : ∀ y e (a : k) v, cls y e (a • v) =
        algebraMap k (Prestack.sheafPair E y).alg.1.zeroHomology a • cls y e v),
      (∀ y e (b : Module.Basis (Fin (Module.finrank k V.carrier)) k V.carrier),
        Function.Bijective fun r : Fin _ → (Prestack.sheafPair E y).alg.1.zeroHomology =>
          ∑ i, r i • cls y e (b i)) ∧
      (∀ y (e e' : TorsorFrame η y) (m : e.torsor ⟶ e'.torsor),
        Nonempty (SSet.Edge.CompStruct ((nerve.edgeMk m).map η.left) e'.edge e.edge) → ∀ v,
          cls y e v = scalarExtension (pointScalars E e') (cls y e') (hcls y e')
            (V.frameChange m v)) ∧
      ∀ {y y' : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (ε : SSet.Edge y y')
        (o : PowerTorsor k H n) (e : SSet.Edge (η.left.app _ (ComposableArrows.mk₀ o)) y.1.1)
        (e' : SSet.Edge (η.left.app _ (ComposableArrows.mk₀ o)) y'.1.1),
        Nonempty (SSet.Edge.CompStruct e (ε.map (Prestack.dgPoints.point Y)) e') → ∀ v,
          pairPushClass (Prestack.sheafEdge E ε) (cls y ⟨o, e⟩ v) =
            cls y' ⟨o, e'⟩ v := by
  obtain ⟨Φ, hΦ, hfree, hframe, hedge⟩ := hE
  obtain ⟨cls, hL'⟩ := exists_pairValues E Φ
  have hM : ∀ y, tupleOf ((Prestack.sectionMap Y E).app _ y) = (Prestack.sheafPair E y).tuple :=
    fun y => (Prestack.tupleOf_sectionMap E y).trans (Prestack.tuple_sheafPair E y).symm
  let j : ∀ y, Fin (Prestack.sheafPair E y).tuple.index.card := fun _ => (0 : Fin 1)
  have hL : ∀ y e v, pairClass rfl (j y) (cls y e v) = Φ y _ (hM y) (j y) e v :=
    fun y => hL' y _ rfl (hM y) (j y)
  have hcls : ∀ y e (a : k) v, cls y e (a • v) =
      algebraMap k (Prestack.sheafPair E y).alg.1.zeroHomology a • cls y e v := fun y e a v => by
    refine (bijective_pairClass rfl (j y)).1 ((hL y e _).trans ((hΦ y _ (hM y) _ e a v).trans ?_))
    refine Eq.trans ?_ (pairClass_smul rfl (j y) _ _).symm
    exact congrArg₂ (· • ·) ((pairRing rfl).commutes a).symm (hL y e v).symm
  refine ⟨cls, hcls, fun y e b => ?_, fun y e e' m hs v => ?_, fun {y y'} ε o e e' hs v => ?_⟩
  · choose w hw using fun i => QuotientAddGroup.mk_surjective (Φ y _ (hM y) (j y) e (b i))
    exact bijective_sum_smul_pairClass rfl (fun i => (hw i).trans (hL y e (b i)).symm)
      (hfree y _ (hM y) _ e b w hw)
  · refine (bijective_pairClass rfl (j y)).1 ((hL y e v).trans ?_)
    refine (hframe y _ (hM y) _ e e' m hs (frameScalars e' rfl)
      (isScalars_frameScalars e' (hM y) rfl) v).trans ?_
    exact (map_scalarExtension_of_semilinear (γ := pairClass rfl (j y)) (ρ := pairRing rfl)
      (pairClass_smul rfl (j y)) (fun r => rfl) (hcls y e') _ (hL y e') _).symm
  · revert e e'
    suffices hh : ∀ (ε : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋1⦌)
        (h₁ : (Prestack.dgPoints Y : SSet.{u + 1}).δ 1 ε = y)
        (h₀ : (Prestack.dgPoints Y : SSet.{u + 1}).δ 0 ε = y')
        (e : SSet.Edge (η.left.app _ (ComposableArrows.mk₀ o)) y.1.1)
        (e' : SSet.Edge (η.left.app _ (ComposableArrows.mk₀ o)) y'.1.1),
        Nonempty (SSet.Edge.CompStruct e
          ((SSet.Edge.mk ε h₁ h₀ : SSet.Edge y y').map (Prestack.dgPoints.point Y)) e') →
        pairPushClass (Prestack.sheafEdge E (SSet.Edge.mk ε h₁ h₀ : SSet.Edge y y'))
          (cls y ⟨o, e⟩ v) = cls y' ⟨o, e'⟩ v from
      fun e e' hs => hh ε.edge ε.src_eq ε.tgt_eq e e' hs
    intro ε₀ h₁ h₀ e e' hs
    subst h₁ h₀
    exact pushClass_sheafEdge_eq E ε₀ fun hX hY h₁ h₀ i i' hij x x' hx hx' =>
      hedge ε₀ h₁ h₀ i i' hij o e e' hs v x x'
        (hx.trans (hL' _ _ hX h₁ i ⟨o, e⟩ v)) (hx'.trans (hL' _ _ hY h₀ i' ⟨o, e'⟩ v))

variable {I : Type (u + 1)} [Category.{u + 1} I] (Q : I ⥤ PowerTorsor k H n)
  {d : nerve I ⟶ (Prestack.dgPoints Y : SSet.{u + 1})}

/-- **Two sheaves with the classes of one representation have one homology of degree zero**,
naturally along a diagram of dg points with frames natural in it. -/
theorem exists_equiv_sheafHomology [Quasicategory Y.points] {V : PowerRepresentation k H n}
    {E E' : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌} (hE : HasFrameClasses η V E)
    (hE' : HasFrameClasses η V E')
    (f : ∀ a : I, SSet.Edge (η.left.app _ (ComposableArrows.mk₀ (Q.obj a)))
      (d.app (op ⦋0⦌) (nerveEquiv.symm a)).1.1)
    (hf : ∀ {a b : I} (θ : a ⟶ b), homMk (f a).toTruncated ≫
        homMk (((nerve.edgeMk θ).map d).map (Prestack.dgPoints.point Y)).toTruncated =
      homMk ((nerve.edgeMk (Q.map θ)).map η.left).toTruncated ≫ homMk (f b).toTruncated) :
    ∃ γ : ∀ a, (Prestack.sheafPair E (d.app _ (nerveEquiv.symm a))).module.toDGModule.homology 0 ≃+
        (Prestack.sheafPair E' (d.app _ (nerveEquiv.symm a))).module.toDGModule.homology 0,
      (∀ a (r : (Prestack.sheafPair E (d.app _ (nerveEquiv.symm a))).alg.1.zeroHomology)
        (r' : (Prestack.sheafPair E' (d.app _ (nerveEquiv.symm a))).alg.1.zeroHomology), r ≍ r' →
          ∀ c, γ a (r • c) = r' • γ a c) ∧
      ∀ {a b : I} (θ : a ⟶ b) c,
        γ b (pairPushClass (Prestack.sheafEdge E ((nerve.edgeMk θ).map d)) c) =
          pairPushClass (Prestack.sheafEdge E' ((nerve.edgeMk θ).map d)) (γ a c) := by
  obtain ⟨φ, hφ, hφε⟩ := exists_sheafRingEquiv E E'
  obtain ⟨cls, hcls, hb, hframe, hedge⟩ := exists_frameClasses hE
  obtain ⟨cls', hcls', hb', hframe', hedge'⟩ := exists_frameClasses hE'
  let y : I → (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌ := fun a => d.app _ (nerveEquiv.symm a)
  let e : ∀ a, TorsorFrame η (y a) := fun a => ⟨Q.obj a, f a⟩
  let b := Module.finBasis k V.carrier
  have step : ∀ {y y' : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (ε : SSet.Edge y y')
      (e : TorsorFrame η y) (e' : TorsorFrame η y') (m : e.torsor ⟶ e'.torsor)
      (w : SSet.Edge (η.left.app _ (ComposableArrows.mk₀ e.torsor)) y'.1.1),
      Nonempty (SSet.Edge.CompStruct e.edge (ε.map (Prestack.dgPoints.point Y)) w) →
      Nonempty (SSet.Edge.CompStruct ((nerve.edgeMk m).map η.left) e'.edge w) →
      ∀ (γ : (Prestack.sheafPair E y).module.toDGModule.homology 0 ≃+
          (Prestack.sheafPair E' y).module.toDGModule.homology 0)
        (δ : (Prestack.sheafPair E y').module.toDGModule.homology 0 ≃+
          (Prestack.sheafPair E' y').module.toDGModule.homology 0),
        (∀ v, γ (cls y e v) = cls' y e v) →
        (∀ r c, δ (r • c) = φ y' r • δ c) →
        (∀ v, δ (cls y' e' v) = cls' y' e' v) →
        ∀ v, δ (pairPushClass (Prestack.sheafEdge E ε) (cls y e v)) =
          pairPushClass (Prestack.sheafEdge E' ε) (γ (cls y e v)) := by
    intro y y' ε e e' m w h₁ h₂ γ δ hγ hδ hδe v
    rw [hγ v, hedge ε _ e.edge w h₁ v, hedge' ε _ e.edge w h₁ v, hframe _ ⟨_, w⟩ e' m h₂ v,
      hframe' _ ⟨_, w⟩ e' m h₂ v]
    exact map_scalarExtension_of_semilinear hδ
      (fun r => eq_of_heq ((hφ y' _).symm.trans
        (pointScalars_heq E E' e' r))) (hcls y' e') (hcls' y' e') hδe _
  choose γ hsmul hγ using fun a => exists_semilinearEquiv_of_bases (φ (y a)) b
    (hcls (y a) (e a)) (hcls' (y a) (e a)) (hb _ (e a) b) (hb' _ (e a) b)
  refine ⟨γ, fun a r r' h c => ?_, fun {a a'} θ c => ?_⟩
  · obtain rfl : φ (y a) r = r' :=
      eq_of_heq ((hφ (y a) r).symm.trans h)
    exact hsmul a r c
  let ε := (nerve.edgeMk θ).map d
  obtain ⟨w, hw⟩ := TwoCells.exists_homMk_eq
    (homMk (f a).toTruncated ≫ homMk (ε.map (Prestack.dgPoints.point Y)).toTruncated)
  have h₁ := (TwoCells.nonempty_compStruct_iff (f a) (ε.map (Prestack.dgPoints.point Y)) w).2
    hw.symm
  have h₂ := (TwoCells.nonempty_compStruct_iff ((nerve.edgeMk (Q.map θ)).map η.left) (f a') w).2
    ((hf θ).symm.trans hw.symm)
  exact semilinear_comm_of_basis (γ := γ a) (δ := γ a')
    (pairPushClass (Prestack.sheafEdge E ε))
    (pairPushClass (Prestack.sheafEdge E' ε)) (hsmul a) (hsmul a')
    (hφε ε) (hb _ (e a) b).2
    (fun i => step ε (e a) (e a') (Q.map θ) w h₁ h₂ (γ a) (γ a') (hγ a) (hsmul a') (hγ a') (b i)) c

/-- The value of a sheaf with the classes of a representation at a point with a frame has no
homology where the algebra of the point has none. -/
theorem homologyVanishes_sheafPair {V : PowerRepresentation k H n}
    {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌} (hE : HasFrameClasses η V E)
    {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : TorsorFrame η y) (q : ℤ)
    (hA : ∀ r ∈ (Prestack.sheafPair E y).alg.1.obj.deg q,
      (Prestack.sheafPair E y).alg.1.obj.d r = 0 →
      ∃ b ∈ (Prestack.sheafPair E y).alg.1.obj.deg (q + 1),
        (Prestack.sheafPair E y).alg.1.obj.d b = r) :
    (Prestack.sheafPair E y).module.toDGModule.HomologyVanishes q := by
  obtain ⟨Φ, hΦ, hfree, -, -⟩ := hE
  let X := Prestack.sheafPair E y
  have hy : tupleOf ((Prestack.sectionMap Y E).app _ y) = X.tuple :=
    (Prestack.tupleOf_sectionMap E y).trans (Prestack.tuple_sheafPair E y).symm
  let b := Module.finBasis k V.carrier
  choose w hw using fun i =>
    QuotientAddGroup.mk_surjective (Φ y X.tuple hy (0 : Fin 1) e (b i))
  let c := (constIncl X.alg.1).app (op ⦋0⦌)
  have hc : Function.Bijective c.hom.toAlgHom := DGModule.constIncl_zero_bijective (R := X.alg.1)
  have hdeg : ∀ {i : ℤ} {x}, x ∈ ((tensorForms X.alg.1).obj (op ⦋0⦌)).obj.deg i →
      ∃ a ∈ X.alg.1.obj.deg i, c.hom.toAlgHom a = x := fun {i x} hx => by
    obtain ⟨a, rfl⟩ := hc.2 x
    exact ⟨_, (DirectSum.decompose X.alg.1.obj.deg a i).2,
      (CommDGAlgCat.map_decompose c a i).trans (DirectSum.decompose_of_mem_same _ hx)⟩
  have hv : (levelModule X.tuple (0 : Fin 1)).HomologyVanishes q := by
    refine homologyVanishes_of_isFreelyGenerated (hfree y _ hy _ e b w hw) q fun r hr hdr => ?_
    obtain ⟨a, ha, rfl⟩ := hdeg hr
    obtain ⟨z, hz, hdz⟩ := hA a ha (hc.1 ((c.hom.map_d a).trans (hdr.trans (map_zero _).symm)))
    exact ⟨_, c.hom.map_mem hz, (c.hom.map_d z).symm.trans (congrArg c.hom.toAlgHom hdz)⟩
  intro u hu
  exact SemifreePair.mem_boundaries_toLevel_zero_iff.1
    (hv (SemifreePair.mem_cycles_toLevel_zero_iff.2 hu))

end LanglandsTheory

end
