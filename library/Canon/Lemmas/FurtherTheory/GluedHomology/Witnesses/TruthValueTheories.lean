/-
Classification of the homology theories and disk algebras with values in truth values.
-/
import Canon.Lemmas.FurtherTheory.GluedHomology.InvariantFunctors
import Canon.Lemmas.FurtherTheory.GluedHomology.Witnesses.TruthValues

/-!
# All homology theories and disk algebras with values in truth values

There are two disk algebras with values in truth values and, on a class of manifolds glued from
disks, two homology theories: the void property and that of being non-empty.

## Main results

* `FurtherTheory.GluedHomology.eq_or_eq_of_isExcisive`
* `FurtherTheory.GluedHomology.eq_or_eq_of_isSymMonFunctor`
* `FurtherTheory.GluedHomology.ι_comp_ofInvariant_eq_iff`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

namespace FurtherTheory.GluedHomology

variable {n : ℕ} {P : ManifoldClass.{u} n}

/-- The homology theories with values in truth values are the void property and that of being
non-empty. -/
theorem eq_or_eq_of_isExcisive (hP : GluedManifold.IsGluedClass n P.Mem)
    {F : MfldOp P ⟶ nerve PropFam.{u + 1}} (h : IsExcisive P PropFam.proj F) :
    F = ofInvariant (fun _ => False) (fun _ _ _ h => h) ∨
      F = ofInvariant (U := Mfld.forget P) (fun M => Nonempty M) fun _ _ g h => h.map g.1 := by
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_ofInvariant (fun _ _ => Mfld.injective_forget_map) h.1
  rcases forall_not_or_forall_iff_nonempty Q hQ hP h with h | h
  · obtain rfl : Q = fun _ => False := funext fun M => eq_false (h M)
    exact Or.inl rfl
  · obtain rfl : Q = fun M : Mfld P => Nonempty M := funext fun M => propext (h M)
    exact Or.inr rfl

/-- The disk algebras with values in truth values are the void property and that of being
non-empty. -/
theorem eq_or_eq_of_isSymMonFunctor {G : (DiskOp P : SSet.{u + 1}) ⟶ nerve PropFam.{u + 1}}
    (hG : IsSymMonFunctor ((DiskOp P).ι ≫ MfldOp.proj P) PropFam.proj G) :
    G = (DiskOp P).ι ≫ ofInvariant (fun _ => False) (fun _ _ _ h => h) ∨
      G = (DiskOp P).ι ≫ ofInvariant (fun M : Mfld P => Nonempty M) fun _ _ g h => h.map g.1 := by
  obtain ⟨w, hw, hmono, hco⟩ := exists_valOf_iff (R := Mfld.IsDiskUnion)
    (fun _ _ => Mfld.injective_forget_map) hG.1
      fun e he => hG.2 e (isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ he)
  have hGQ (Q : Mfld P → Prop) (hQ : ∀ ⦃M N : Mfld P⦄, (M ⟶ N) → Q M → Q N)
      (h : ∀ D : Mfld P, D.IsDiskUnion → (w D ↔ Q D)) : G = (DiskOp P).ι ≫ ofInvariant Q hQ := by
    refine PropFam.hom_ext_valOf (hG.1.trans ?_) fun v a => ((hw v a).trans
      (exists_congr fun ha => h _ ((vertex_mem_fullSubcomplex_iff _).1 v.2 ⟨a, ha⟩))).trans
        (valOf_ofInvariant_iff hQ v.1 a).symm
    rw [Category.assoc, ofInvariant_comp_proj]
  have hempty (D : Mfld P) (hD : D.IsDiskUnion) (hD' : IsEmpty D) : ¬ w D := fun h =>
    let ⟨a, _⟩ := hco (Fam.Hom.ofEmpty (Fam.singleObj _ _ D)) (fun i => i.elim0) (fun _ => hD)
      (isCoCartesianEdge_edge_of_isEmpty hD' (fun Z => Mfld.nonempty_unique_hom_of_isEmpty D Z) _)
        (0 : Fin 1) h
    a.elim0
  let R : Mfld P := ⟨TopCat.of (ULift.{u} (EuclideanSpace ℝ (Fin n))), P.disk⟩
  let eR : R ≃ₜ Fin 1 × EuclideanSpace ℝ (Fin n) :=
    Homeomorph.ulift.trans (Homeomorph.uniqueProd (Fin 1) _).symm
  have hdisk : ∀ (k : ℕ) (D : Mfld P) (_ : D ≃ₜ Fin k × EuclideanSpace ℝ (Fin n)), w D → w R := by
    intro k
    induction k with
    | zero => exact fun D e h => (hempty D ⟨0, ⟨e⟩⟩ e.isEmpty h).elim
    | succ k ih =>
      intro D e h
      let A : Mfld P := ⟨TopCat.of (ULift.{u} (Fin k × EuclideanSpace ℝ (Fin n))),
        P.of_homeomorph_fin_prod Homeomorph.ulift⟩
      let φ : D ≃ₜ A.sum R := e.trans ((finSumFinEquiv.symm.toHomeomorphOfDiscrete.prodCongr
        (.refl _)).trans (Homeomorph.sumProdDistrib.trans (Homeomorph.ulift.symm.sumCongr eR.symm)))
      have hS : (A.sum R).IsDiskUnion := ⟨k + 1, ⟨φ.symm.trans e⟩⟩
      obtain ⟨a, -, ha⟩ := hco _ (Fin.forall_fin_two.2 ⟨⟨k, ⟨Homeomorph.ulift⟩⟩, ⟨1, ⟨eR⟩⟩⟩)
        (fun _ => hS) (isCoCartesianEdge_edge_ofPair (hC := Mfld.continuous_comp)
          (Mfld.isBinaryDisjointUnion_sum A R)) (0 : Fin 1)
            (hmono D _ ⟨k + 1, ⟨e⟩⟩ hS ⟨⟨φ, φ.continuous⟩, φ.isEmbedding⟩ h)
      rcases (Fin.exists_fin_two (p := fun a => w ((Fam.pair _ _ A R).2 a))).1 ⟨a, ha⟩ with h | h
      exacts [ih A Homeomorph.ulift h, h]
  by_cases h : w R
  · refine Or.inr (hGQ _ _ fun D hD => ⟨fun h' => ?_, fun ⟨x⟩ => ?_⟩)
    · by_contra hD'
      exact hempty D hD (not_nonempty_iff.1 hD') h'
    · obtain ⟨g, hg, -⟩ := P.exists_chart D.2 x
      exact hmono R D ⟨1, ⟨eR⟩⟩ hD ⟨⟨fun y => g y.down, hg.continuous.comp continuous_uliftDown⟩,
        hg.isEmbedding.comp Homeomorph.ulift.isEmbedding⟩ h
  · exact Or.inl (hGQ _ _ fun D ⟨k, ⟨e⟩⟩ => ⟨fun h' => h (hdisk k D e h'), False.elim⟩)

/-- The maps of two properties agree on disks exactly if the disjoint unions of disks with the one
property are those with the other. -/
theorem ι_comp_ofInvariant_eq_iff {Q R : Mfld P → Prop} (hQ : ∀ ⦃M N⦄, (M ⟶ N) → Q M → Q N)
    (hR : ∀ ⦃M N⦄, (M ⟶ N) → R M → R N) :
    (DiskOp P).ι ≫ ofInvariant (hC := Mfld.continuous_comp) Q hQ =
        (DiskOp P).ι ≫ ofInvariant (U := Mfld.forget P) R hR ↔
      ∀ D : Mfld P, D.IsDiskUnion → (Q D ↔ R D) := by
  refine ⟨fun h D hD => ?_, fun h => PropFam.hom_ext_valOf ?_ fun v a => ?_⟩
  · let x : (DiskOp P : SSet.{u + 1}) _⦋0⦌ := ⟨vertex (Fam.singleObj _ _ D),
      (vertex_mem_fullSubcomplex_iff _).2 fun _ => hD⟩
    have h' : PropFam.valOf (ofInvariant (hC := Mfld.continuous_comp) Q hQ) x.1 0 ↔
        PropFam.valOf (ofInvariant (U := Mfld.forget P) R hR) x.1 0 :=
      iff_of_eq (congrArg (fun φ => PropFam.valOf φ x 0) h)
    rw [valOf_ofInvariant_iff, valOf_ofInvariant_iff] at h'
    exact ⟨fun hQ => (h'.1 ⟨Nat.one_pos, hQ⟩).2, fun hR => (h'.2 ⟨Nat.one_pos, hR⟩).2⟩
  · rw [Category.assoc, Category.assoc, ofInvariant_comp_proj, ofInvariant_comp_proj]
  · exact ((valOf_ofInvariant_iff hQ v.1 a).trans (exists_congr fun ha =>
      h _ ((vertex_mem_fullSubcomplex_iff _).1 v.2 ⟨a, ha⟩))).trans
        (valOf_ofInvariant_iff hR v.1 a).symm

/-- The void property and that of being non-empty are different disk algebras. -/
theorem ι_comp_ofInvariant_false_ne (P : ManifoldClass.{u} n) :
    (DiskOp P).ι ≫ ofInvariant (fun _ => False) (fun _ _ _ h => h) ≠
      (DiskOp P).ι ≫ ofInvariant (fun M : Mfld P => Nonempty M) fun _ _ g h => h.map g.1 := fun h =>
  ((ι_comp_ofInvariant_eq_iff _ _).1 h
    ⟨TopCat.of (ULift.{u} (EuclideanSpace ℝ (Fin n))), P.disk⟩
      ⟨1, ⟨Homeomorph.ulift.trans (Homeomorph.uniqueProd (Fin 1) _).symm⟩⟩).2 ⟨⟨0⟩⟩

end FurtherTheory.GluedHomology
