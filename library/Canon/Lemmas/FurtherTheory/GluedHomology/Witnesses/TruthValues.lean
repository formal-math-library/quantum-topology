/-
Homology theories for a class of manifolds with values in truth values.
-/
import Canon.Lemmas.FactorizationHomology.DiscLikeUnion
import Canon.Lemmas.FurtherTheory.GluedHomology.DisjointUnion
import Canon.Lemmas.FurtherTheory.GluedHomology.InvariantCocone
import Canon.Lemmas.FurtherTheory.GluedHomology.Witnesses.DiscLike
import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Examples
import Canon.Lemmas.InfinityCat.OperadicNerveFactor
import Canon.Lemmas.InfinityCat.OperadicNervePair

/-!
# Homology theories with values in truth values

The truth values, with disjunction as tensor product and as colimit, are a symmetric monoidal
∞-category.  A property `Q` of the manifolds of a class that is inherited along embeddings is a map
from the manifolds to truth values.  This file says when it is a symmetric monoidal functor, when
it satisfies ⊗-excision, and when it is a left Kan extension from disks.

## Main results

* `isSymMonFunctor_ofInvariant_iff`, `isExcisive_ofInvariant_iff`,
  `isLeftKanExtendedAt_ofInvariant_iff`: what each of the three conditions says about `Q`.
* `isExcisive_ofInvariant_nonempty`, `isLeftKanExtendedAt_ofInvariant_nonempty`: being non-empty is
  a homology theory and a left Kan extension from disks.
* `forall_not_or_forall_iff_nonempty`: on a class of manifolds glued from disks the only other one
  is the void property.
* `exists_isSymMonFunctor_not_isExcisive`: in positive dimension there is a symmetric monoidal
  functor to truth values that is no homology theory.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat InfinityCat.OperadicNerve
open FactorizationHomology
open FactorizationHomology.IsExcisive (IsDiscLike IsCollarInterval isDiscLike_Ico_of_lt
  isDiscLike_Ioc_of_lt)

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} {P : ManifoldClass.{u} n} (Q : Mfld P → Prop)
  (hQ : ∀ ⦃M N : Mfld P⦄, (M ⟶ N) → Q M → Q N)

omit hQ in
/-- The members of the target of a coCartesian morphism of families embed in manifolds with every
property that disjoint unions keep and that the members sent to them have. -/
theorem exists_hom_of_isCoCartesianEdge_edge
    {X Y : Fam (Mfld.forget P) Mfld.continuous_comp} (F : X ⟶ Y)
    (he : IsCoCartesianEdge (MfldOp.proj P) (edge F)) (R : Fin Y.1 → Mfld P → Prop)
    (h₀ : ∀ j (M : Mfld P), IsEmpty M → R j M) (h₂ : ∀ j M N, R j M → R j N → R j (M.sum N))
    (hX : ∀ j i, Fam.Hom.index F i = some j → R j (X.2 i)) (j : Fin Y.1) :
    ∃ S, R j S ∧ Nonempty (Y.2 j ⟶ S) := by
  obtain ⟨S₀, -, hS₀, hu⟩ := Mfld.exists_empty P
  choose Z inc hR hZ using fun j => exists_isDisjointUnion (U := Mfld.forget P)
    Mfld.continuous_comp (R j) ⟨S₀, h₀ j S₀ hS₀, hS₀, hu⟩
    (fun A B hA hB => ⟨_, _, _, h₂ j A B hA hB, Mfld.isBinaryDisjointUnion_sum A B⟩)
    {i : Fin X.1 // Fam.Hom.index F i = some j} (fun i => X.2 i) fun i => hX j i i.2
  let A := memberSubcomplex (Mfld.forget P) Mfld.continuous_comp fun _ => True
  have hA : ∀ {X Y : Fam (Mfld.forget P) Mfld.continuous_comp} (G : X ⟶ Y),
      edge G ∈ A.obj (op ⦋1⦌) := fun G v i => trivial
  obtain ⟨H, hH⟩ := exists_hom_of_isCoCartesianEdge A F
    (Fam.pushHom X (Fam.Hom.index F) Z inc hZ) some (hA _) (hA _)
    (isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ he) fun i => by
      rw [Fam.index_pushHom]
      cases Fam.Hom.index F i <;> rfl
  obtain ⟨f, -⟩ := Fam.Hom.exists_of_index_eq_some H (a := j) (b := j) (by rw [hH])
  exact ⟨Z j, hR j, ⟨f⟩⟩

/-- The map to truth values of a property that is inherited along embeddings is a symmetric monoidal
functor exactly if the empty manifolds do not have the property and a disjoint union has it only if
one of its two summands has it. -/
theorem isSymMonFunctor_ofInvariant_iff :
    IsSymMonFunctor (MfldOp.proj P) PropFam.proj.{u + 1} (ofInvariant Q hQ) ↔
      (∀ M : Mfld P, IsEmpty M → ¬ Q M) ∧ ∀ M N : Mfld P, Q (M.sum N) → Q M ∨ Q N := by
  constructor
  · intro h
    refine ⟨fun M hM hQM => ?_, fun M N hMN => ?_⟩
    · have h1 := h.2 _ (isCoCartesianEdge_edge_of_isEmpty (U := Mfld.forget P)
        (hC := Mfld.continuous_comp) (S₀ := M) hM (fun Z => Mfld.nonempty_unique_hom_of_isEmpty M Z)
        (Fam.Hom.ofEmpty _))
      rw [ofInvariant_app_edge, PropFam.isCoCartesianEdge_iff] at h1
      obtain ⟨a, -⟩ := (h1 (0 : Fin 1)).1 hQM
      exact a.elim0
    · have h1 := h.2 _ (isCoCartesianEdge_edge_ofPair (hC := Mfld.continuous_comp)
        (Mfld.isBinaryDisjointUnion_sum M N))
      rw [ofInvariant_app_edge, PropFam.isCoCartesianEdge_iff] at h1
      obtain ⟨a, -, ha⟩ := (h1 (0 : Fin 1)).1 hMN
      exact Fin.exists_fin_two.1 ⟨a, ha⟩
  · rintro ⟨h₀, h₂⟩
    refine ⟨ofInvariant_comp_proj Q hQ, fun e he => ?_⟩
    obtain ⟨X, Y, F, rfl⟩ := exists_edge_eq e
    rw [ofInvariant_app_edge]
    refine PropFam.isCoCartesianEdge_of_forall_mem _ fun j hj => ?_
    obtain ⟨S, hS, ⟨f⟩⟩ := exists_hom_of_isCoCartesianEdge_edge F he
      (fun j M => Q M → ∃ i, Fam.Hom.index F i = some j ∧ Q (X.2 i))
      (fun _ M hM h => (h₀ M hM h).elim) (fun _ M N hM hN h => (h₂ M N h).elim hM hN)
      (fun _ i hi h => ⟨i, hi, h⟩) j
    exact hS (hQ f hj)

include hQ in
/-- A property that is inherited along embeddings, that no empty manifold has, and that a disjoint
union of two manifolds has only if one of them has it, passes to a member of every finite disjoint
open cover. -/
theorem exists_of_disjoint_cover (h₀ : ∀ M : Mfld P, IsEmpty M → ¬ Q M)
    (h₂ : ∀ M N : Mfld P, Q (M.sum N) → Q M ∨ Q N) {M : Mfld P} {k : ℕ} {W : Fin k → Set M}
    (hd : Pairwise (Function.onFun Disjoint W)) (hc : ⋃ i, W i = Set.univ)
    (hW : ∀ i, P.Mem (W i)) (h : Q M) : ∃ i, Q ⟨TopCat.of (W i), hW i⟩ := by
  let N : Fin k → Mfld P := fun i => ⟨TopCat.of (W i), hW i⟩
  obtain ⟨S₀, -, hS₀, hu⟩ := Mfld.exists_empty P
  obtain ⟨S, inc, hS, hinc⟩ := exists_isDisjointUnion (U := Mfld.forget P) Mfld.continuous_comp
    (fun S => Q S → ∃ i, Q (N i)) ⟨S₀, fun h => (h₀ S₀ hS₀ h).elim, hS₀, hu⟩
    (fun A B hA hB => ⟨_, _, _, fun h => (h₂ A B h).elim hA hB,
      Mfld.isBinaryDisjointUnion_sum A B⟩) (Fin k) N fun i h => ⟨i, h⟩
  let j : ∀ i, N i ⟶ M := fun i => ⟨⟨Subtype.val, continuous_subtype_val⟩, .subtypeVal⟩
  have hj : (fun i => Set.range (j i).1) = W := funext fun i => Subtype.range_coe
  obtain ⟨f, -⟩ := Mfld.exists_hom_of_cover j
    (by change _root_.Pairwise (Function.onFun Disjoint fun i => Set.range (j i).1); rwa [hj])
    (by rwa [hj]) inc hinc.2.1
  exact hS (hQ f h)

/-- **Excision with values in truth values.**  The map to truth values of a property that is
inherited along embeddings satisfies ⊗-excision exactly if no empty manifold has the property, a
disjoint union has it only if one of its summands has it, and a manifold with a collar-gluing has
it only if one of the two pieces has it. -/
theorem isExcisive_ofInvariant_iff :
    IsExcisive P PropFam.proj.{u + 1} (ofInvariant Q hQ) ↔
      ((∀ M : Mfld P, IsEmpty M → ¬ Q M) ∧ ∀ M N : Mfld P, Q (M.sum N) → Q M ∨ Q N) ∧
        ∀ (M : Mfld P) (f : C(M, ℝ)), IsCollarGluing n f →
          ∀ (h₁ : P.Mem (f ⁻¹' Set.Ico (-1 : ℝ) 1)) (h₂ : P.Mem (f ⁻¹' Set.Ioc (-1 : ℝ) 1)),
            P.Mem ((f ⁻¹' {(0 : ℝ)}) × ℝ) → Q M →
              Q ⟨TopCat.of (f ⁻¹' Set.Ico (-1 : ℝ) 1), h₁⟩ ∨
                Q ⟨TopCat.of (f ⁻¹' Set.Ioc (-1 : ℝ) 1), h₂⟩ := by
  refine and_congr_left' (isSymMonFunctor_ofInvariant_iff Q hQ) |>.trans ?_
  refine and_congr_right fun ⟨hQ₀, hQ₂⟩ => forall₃_congr fun M f hf => forall₃_congr
    fun h₁ h₂ h₀ => ?_
  have i₁ : IsDiscLike (Set.Ico (-1 : ℝ) 1) := isDiscLike_Ico_of_lt (by norm_num) le_rfl
  have i₂ : IsDiscLike (Set.Ioc (-1 : ℝ) 1) := isDiscLike_Ioc_of_lt le_rfl (by norm_num)
  refine (exists_isColimitCocone_nerveCocone_ofInvariant_iff (fun _ _ => Mfld.injective_forget_map)
    Q hQ (preimageCocone P f) ⟨⟨_, i₁, h₁⟩⟩).trans (imp_congr_right fun _ => ⟨?_, ?_⟩)
  · rintro ⟨⟨⟨U, ⟨k, I, hI, hd, rfl⟩, hU⟩⟩, hX⟩
    let W : ∀ i, Set (f ⁻¹' ⋃ j, I j) := fun i => Subtype.val ⁻¹' (f ⁻¹' I i)
    have e : ∀ i, Nonempty (f ⁻¹' I i ≃ₜ W i) := fun i =>
      ⟨(Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (s := f ⁻¹' I i)
        fun x hx => ⟨⟨x, Set.mem_iUnion.2 ⟨i, hx⟩⟩, rfl⟩).symm⟩
    obtain ⟨i, hi⟩ := exists_of_disjoint_cover Q hQ hQ₀ hQ₂ (M := ⟨TopCat.of _, hU⟩) (W := W)
      (fun _ _ hij => ((hd hij).preimage f).preimage _)
      (Set.eq_univ_of_forall fun x =>
        let ⟨j, hj⟩ := Set.mem_iUnion.1 (show f x.1 ∈ ⋃ j, I j from x.2)
        Set.mem_iUnion.2 ⟨j, hj⟩)
      (fun i => (e i).elim (P.of_homeomorph (P.preimage_collarInterval hf h₁ h₂ h₀ (hI i)))) hX
    have hsub : ∀ {A : Set M} (hA : P.Mem A), f ⁻¹' I i ⊆ A → Q ⟨TopCat.of A, hA⟩ := by
      intro A hA h
      let g : C(W i, A) := ⟨fun x => ⟨x.1.1, h x.2⟩, by fun_prop⟩
      have hg : Function.Injective g := fun x y hxy =>
        Subtype.ext (Subtype.ext (congrArg (fun z : A => z.1) hxy))
      exact hQ (Mfld.homOfInjective g hg) hi
    rcases hI i with ⟨a, -, ha, hJ⟩ | ⟨a, b, ha, -, hb, hJ⟩ | ⟨b, hb, -, hJ⟩
    · exact Or.inl (hsub h₁ (Set.preimage_mono (hJ ▸ Set.Ico_subset_Ico_right ha)))
    · exact Or.inl (hsub h₁ (Set.preimage_mono
        (hJ ▸ fun x hx => ⟨ha.trans hx.1.le, hx.2.trans_le hb⟩)))
    · exact Or.inr (hsub h₂ (Set.preimage_mono (hJ ▸ Set.Ioc_subset_Ioc_left hb)))
  · rintro (h | h)
    exacts [⟨⟨⟨_, i₁, h₁⟩⟩, h⟩, ⟨⟨⟨_, i₂, h₂⟩⟩, h⟩]

/-- The map to truth values of a property that is inherited along embeddings is a left Kan extension
from disks at a manifold exactly if the manifold has the property only if it contains a disjoint
union of disks with the property. -/
theorem isLeftKanExtendedAt_ofInvariant_iff (M : Mfld P) :
    IsLeftKanExtendedAt PropFam.proj.{u + 1} (MfldOp.proj P) (DiskOp P) (ofInvariant Q hQ)
      (mfldVertex M) ↔ (Q M → ∃ D : Mfld P, D.IsDiskUnion ∧ Nonempty (D ⟶ M) ∧ Q D) :=
  exists_isColimitCocone_cocone_ofInvariant_iff Q hQ (fun _ _ f => Mfld.injective_forget_map f)
    (DiskOp P) Mfld.IsDiskUnion (fun v => vertex_mem_fullSubcomplex_iff v) M (mfldVertex M) rfl

/-- **Being non-empty** is a homology theory with values in truth values. -/
theorem isExcisive_ofInvariant_nonempty (P : ManifoldClass.{u} n) :
    IsExcisive P PropFam.proj.{u + 1}
      (ofInvariant (fun M : Mfld P => Nonempty M) fun _ _ g h => h.map g.1) := by
  refine (isExcisive_ofInvariant_iff _ _).2 ⟨⟨fun M hM => not_nonempty_iff.2 hM, ?_⟩, ?_⟩
  · rintro M N ⟨x | x⟩
    exacts [Or.inl ⟨x⟩, Or.inr ⟨x⟩]
  · rintro M f hf - - - ⟨x⟩
    rcases lt_or_ge (f x) 1 with h | h
    · exact Or.inl ⟨x, (hf.2.1 x).1, h⟩
    · exact Or.inr ⟨x, lt_of_lt_of_le (by norm_num) h, (hf.2.1 x).2⟩

include hQ in
/-- **The homology theories with values in truth values.**  On a class of manifolds glued from
disks, a property that is inherited along embeddings and satisfies ⊗-excision is either void or that
of being non-empty. -/
theorem forall_not_or_forall_iff_nonempty (hP : GluedManifold.IsGluedClass n P.Mem)
    (h : IsExcisive P PropFam.proj.{u + 1} (ofInvariant Q hQ)) :
    (∀ M, ¬ Q M) ∨ ∀ M, Q M ↔ Nonempty M := by
  obtain ⟨⟨h₀, h₂⟩, hg⟩ := (isExcisive_ofInvariant_iff Q hQ).1 h
  let D : Mfld P := ⟨TopCat.of (ULift.{u} (EuclideanSpace ℝ (Fin n))), P.disk⟩
  have hD : ∀ M, Q M → Q D := fun M => by
    refine (hP.least (fun M _ => ∃ hM : P.Mem M, Q ⟨TopCat.of M, hM⟩ → Q D)
      (fun M _ k e => ⟨hP.disks M k e, fun h => ?_⟩) (fun M _ f hf ⟨h₁, i₁⟩ ⟨h₂, i₂⟩ ⟨h₀, _⟩ =>
        ⟨hP.glue M f hf h₁ h₂ h₀, fun h => (hg ⟨TopCat.of M, _⟩ f hf h₁ h₂ h₀ h).elim i₁ i₂⟩)
      M M.2).2
    let W : Fin k → Set M := fun i => {x | (e x).1 = i}
    have φ : ∀ i, Nonempty (W i ≃ₜ EuclideanSpace ℝ (Fin n)) := fun i => by
      refine ⟨((e.symm.isEmbedding.comp (isEmbedding_prodMkRight i)).toHomeomorph.trans
        (Homeomorph.setCongr (Set.ext fun x => ⟨?_, fun hx => ⟨(e x).2, ?_⟩⟩))).symm⟩
      · rintro ⟨y, rfl⟩
        simp [W]
      · rw [← show (e x).1 = i from hx]
        exact e.symm_apply_apply x
    obtain ⟨i, hi⟩ := exists_of_disjoint_cover Q hQ h₀ h₂ (M := ⟨.of M, hP.disks M k e⟩) (W := W)
      (fun i j hij => Set.disjoint_left.2 fun x hi hj => hij (hi.symm.trans hj))
      (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨(e x).1, rfl⟩)
      (fun i => (φ i).elim fun φ => hP.disks _ 1 (φ.trans (Homeomorph.uniqueProd _ _).symm)) h
    obtain ⟨φ⟩ := φ i
    let ψ := φ.trans Homeomorph.ulift.symm
    exact hQ (N := D) ⟨⟨ψ, ψ.continuous⟩, ψ.isEmbedding⟩ hi
  by_cases hQD : Q D
  · refine Or.inr fun M => ⟨fun hM => ?_, fun ⟨x⟩ => ?_⟩
    · by_contra hM'
      exact h₀ M (not_nonempty_iff.1 hM') hM
    · obtain ⟨g, hg, -⟩ := P.exists_chart M.2 x
      exact hQ (M := D) ⟨⟨fun y => g y.down, hg.continuous.comp continuous_uliftDown⟩,
        hg.isEmbedding.comp Homeomorph.ulift.isEmbedding⟩ hQD
  · exact Or.inl fun M hM => hQD (hD M hM)

/-- Being non-empty is a left Kan extension from disks. -/
theorem isLeftKanExtendedAt_ofInvariant_nonempty (M : Mfld P) :
    IsLeftKanExtendedAt PropFam.proj.{u + 1} (MfldOp.proj P) (DiskOp P)
      (ofInvariant (fun M : Mfld P => Nonempty M) fun _ _ g h => h.map g.1) (mfldVertex M) := by
  refine (isLeftKanExtendedAt_ofInvariant_iff _ _ M).2 fun ⟨x⟩ => ?_
  obtain ⟨g, hg, -⟩ := P.exists_chart M.2 x
  exact ⟨⟨TopCat.of (ULift.{u} (EuclideanSpace ℝ (Fin n))), P.disk⟩,
    ⟨1, ⟨Homeomorph.ulift.trans (Homeomorph.uniqueProd (Fin 1) _).symm⟩⟩,
    ⟨⟨fun y => g y.down, hg.continuous.comp continuous_uliftDown⟩,
      hg.isEmbedding.comp Homeomorph.ulift.isEmbedding⟩, ⟨⟨0⟩⟩⟩

/-- **A symmetric monoidal functor that is no homology theory.**  On a class of manifolds of
positive dimension glued from disks, having a compact component, or equally a non-empty compact open
subset, is a symmetric monoidal functor to truth values that does not satisfy ⊗-excision.  It holds
for some manifolds and for no disjoint union of disks. -/
theorem exists_isSymMonFunctor_not_isExcisive (hn : n ≠ 0)
    (hP : GluedManifold.IsGluedClass n P.Mem) :
    ∃ (Q : Mfld P → Prop) (hQ : ∀ ⦃M N : Mfld P⦄, (M ⟶ N) → Q M → Q N),
      IsSymMonFunctor (MfldOp.proj P) PropFam.proj.{u + 1} (ofInvariant Q hQ) ∧
        ¬ IsExcisive P PropFam.proj.{u + 1} (ofInvariant Q hQ) ∧
          (∃ M, Q M) ∧ ∀ D : Mfld P, D.IsDiskUnion → ¬ Q D := by
  let Q : Mfld P → Prop := fun M => ∃ K : Set M, K.Nonempty ∧ IsCompact K ∧ IsOpen K
  have hQ : ∀ ⦃M N : Mfld P⦄, (M ⟶ N) → Q M → Q N := fun M N f ⟨K, h₀, h₁, h₂⟩ =>
    ⟨f.1 '' K, h₀.image _, h₁.image f.1.continuous,
      (P.isOpenEmbedding_of_injective M.2 N.2 f.1.continuous f.2.injective).isOpenMap _ h₂⟩
  have hS : ∃ M, Q M := by
    let S := ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    have : CompactSpace S := Homeomorph.ulift.symm.compactSpace
    obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin (n + 1))))
      (r := 1)).2 zero_le_one
    exact ⟨⟨TopCat.of S, hP.of_homeomorph_sphere Homeomorph.ulift⟩,
      Set.univ, ⟨⟨x, hx⟩, trivial⟩, isCompact_univ, isOpen_univ⟩
  have hD : ∀ D : Mfld P, D.IsDiskUnion → ¬ Q D := by
    rintro D ⟨k, ⟨e⟩⟩ ⟨K, ⟨x, hx⟩, h₁, h₂⟩
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hn)
    have hK := (Homeomorph.isCompact_image e).2 h₁
    have hi : Topology.IsClosedEmbedding fun v : EuclideanSpace ℝ (Fin n) => ((e x).1, v) :=
      ⟨isEmbedding_prodMkRight _, by
        convert (isClosed_singleton (x := (e x).1)).preimage continuous_fst
        exact Set.ext fun y => ⟨fun ⟨_, h⟩ => (congrArg Prod.fst h).symm,
          fun h => ⟨y.2, Prod.ext h.symm rfl⟩⟩⟩
    refine noncompact_univ (EuclideanSpace ℝ (Fin n)) (IsClopen.eq_univ
      ⟨(hi.isCompact_preimage hK).isClosed, (e.isOpenMap _ h₂).preimage hi.continuous⟩
        ⟨(e x).2, x, hx, rfl⟩ ▸ hi.isCompact_preimage hK)
  refine ⟨Q, hQ, (isSymMonFunctor_ofInvariant_iff Q hQ).2
    ⟨fun M hM ⟨K, ⟨x, _⟩, _⟩ => hM.false x, fun M N ⟨K, ⟨x, hx⟩, h₁, h₂⟩ => ?_⟩,
    fun h => ?_, hS, hD⟩
  · rcases x with x | x
    · exact Or.inl ⟨Sum.inl ⁻¹' K, ⟨x, hx⟩, Topology.IsClosedEmbedding.inl.isCompact_preimage h₁,
        h₂.preimage continuous_inl⟩
    · exact Or.inr ⟨Sum.inr ⁻¹' K, ⟨x, hx⟩, Topology.IsClosedEmbedding.inr.isCompact_preimage h₁,
        h₂.preimage continuous_inr⟩
  · rcases forall_not_or_forall_iff_nonempty Q hQ hP h with h | h
    · exact hS.elim h
    · exact hD ⟨TopCat.of (ULift.{u} (EuclideanSpace ℝ (Fin n))), P.disk⟩
        ⟨1, ⟨Homeomorph.ulift.trans (Homeomorph.uniqueProd (Fin 1) _).symm⟩⟩ ((h _).2 ⟨⟨0⟩⟩)

end FurtherTheory.GluedHomology

end
