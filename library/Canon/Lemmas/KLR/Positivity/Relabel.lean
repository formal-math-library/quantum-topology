/-
Renaming the vertices of the Khovanov–Lauda–Rouquier algebras.
-/
import Canon.Lemmas.KLR.Basic
import Canon.Lemmas.KLR.Positivity.Frame

/-!
# Renaming of vertices

An injection of a set of vertices into another carries the generators and the relations of one
algebra `R(ν)` bijectively to those of the other, so a positive frame of the first gives one of the
second. In particular only the vertices that occur in `ν` matter.

* `KLRAlgebra.relabel`: the homomorphism.
* `KLRAlgebra.map_grading_relabel`: it is onto in every degree.
* `KLRAlgebra.hasPositiveFrame_relabel`: the transfer of positive frames.
-/

universe u u' v

noncomputable section

namespace KLRAlgebra

variable {I : Type u} {J : Type u'} {k : Type v} [CommRing k] (e : J ↪ I)
  (Q : I → I → MvPolynomial (Fin 2) k) (ν : Multiset J)

/-- The position of a strand after renaming. -/
def relabelPos : Fin (Multiset.card ν) ≃ Fin (Multiset.card (ν.map e)) :=
  finCongr (Multiset.card_map e ν).symm

/-- The pair of neighbouring strands after renaming. -/
def relabelPair : Fin (Multiset.card ν - 1) ≃ Fin (Multiset.card (ν.map e) - 1) :=
  finCongr (congrArg (· - 1) (Multiset.card_map e ν).symm)

/-- A sequence in the other labels. -/
def relabelFun (s : Seq ν) : Seq (ν.map e) :=
  ⟨fun a => e (s ((relabelPos e ν).symm a)), by
    rw [← Function.comp_def e, ← Multiset.map_map, ← Function.comp_def (Subtype.val s),
      ← Multiset.map_map, Multiset.map_univ_val_equiv, s.2]⟩

/-- The sequences in the two labellings correspond to each other. -/
theorem relabelFun_bijective : Function.Bijective (relabelFun e ν) := by
  refine ⟨fun s t h => Subtype.ext (funext fun a => e.injective ?_), fun t => ?_⟩
  · simpa [relabelFun] using congrFun (congrArg Subtype.val h) (relabelPos e ν a)
  · have ht : ∀ a, ∃ j, e j = t a := fun a => by
      obtain ⟨j, -, hj⟩ := Multiset.mem_map.1
        (Multiset.mem_of_le t.2.le (Multiset.mem_map_of_mem t.1 (Finset.mem_univ_val a)))
      exact ⟨j, hj⟩
    choose f hf using ht
    refine ⟨⟨fun a => f (relabelPos e ν a), Multiset.map_injective e.injective ?_⟩,
      Subtype.ext (funext fun a => ?_)⟩
    · rw [← Function.comp_def f, ← Multiset.map_map, Multiset.map_univ_val_equiv, Multiset.map_map]
      exact (Multiset.map_congr rfl fun a _ => hf a).trans t.2
    · change e (f (relabelPos e ν ((relabelPos e ν).symm a))) = t a
      rw [Equiv.apply_symm_apply, hf]

/-- The sequences in the two labellings. -/
def relabelSeq : Seq ν ≃ Seq (ν.map e) := Equiv.ofBijective _ (relabelFun_bijective e ν)

theorem relabelSeq_apply (s : Seq ν) (a : Fin (Multiset.card ν)) :
    relabelSeq e ν s (relabelPos e ν a) = e (s a) := by
  change e (s ((relabelPos e ν).symm (relabelPos e ν a))) = _
  rw [Equiv.symm_apply_apply]

theorem relabelPos_lo (a : Fin (Multiset.card ν - 1)) :
    relabelPos e ν (lo a) = lo (relabelPair e ν a) := rfl

theorem relabelPos_hi (a : Fin (Multiset.card ν - 1)) :
    relabelPos e ν (hi a) = hi (relabelPair e ν a) := rfl

theorem relabelSeq_swap (s : Seq ν) (a : Fin (Multiset.card ν - 1)) :
    relabelSeq e ν (s.swap a) = (relabelSeq e ν s).swap (relabelPair e ν a) := by
  refine Subtype.ext (funext fun b => ?_)
  obtain ⟨b, rfl⟩ := (relabelPos e ν).surjective b
  change relabelSeq e ν (s.swap a) (relabelPos e ν b) =
    relabelSeq e ν s (Equiv.swap (lo (relabelPair e ν a)) (hi (relabelPair e ν a))
      (relabelPos e ν b))
  rw [← relabelPos_lo, ← relabelPos_hi, (relabelPos e ν).injective.swap_apply, relabelSeq_apply,
    relabelSeq_apply]
  rfl

/-- A generator in the other labels. -/
def relabelGen : Gen ν ≃ Gen (ν.map e) :=
  Equiv.sumCongr (relabelSeq e ν)
    (Equiv.sumCongr ((relabelPos e ν).prodCongr (relabelSeq e ν))
      ((relabelPair e ν).prodCongr (relabelSeq e ν)))

/-- The generators in the other labels, on the free algebra. -/
def relabelFree : FreeAlgebra k (Gen ν) →ₐ[k] FreeAlgebra k (Gen (ν.map e)) :=
  FreeAlgebra.lift k fun g => FreeAlgebra.ι k (relabelGen e ν g)

theorem relabelFree_idemF (s : Seq ν) :
    relabelFree (k := k) e ν (idemF s) = idemF (relabelSeq e ν s) := FreeAlgebra.lift_ι_apply _ _

theorem relabelFree_dotF (a : Fin (Multiset.card ν)) (s : Seq ν) :
    relabelFree (k := k) e ν (dotF a s) = dotF (relabelPos e ν a) (relabelSeq e ν s) :=
  FreeAlgebra.lift_ι_apply _ _

theorem relabelFree_crossF (a : Fin (Multiset.card ν - 1))
    (s : Seq ν) :
    relabelFree (k := k) e ν (crossF a s) = crossF (relabelPair e ν a) (relabelSeq e ν s) :=
  FreeAlgebra.lift_ι_apply _ _

theorem relabelFree_evalTwo (p : MvPolynomial (Fin 2) k)
    (z x y : FreeAlgebra k (Gen ν)) :
    relabelFree e ν (evalTwo p z x y) =
      evalTwo p (relabelFree e ν z) (relabelFree e ν x) (relabelFree e ν y) := by
  simp [evalTwo, map_sum]

theorem relabelFree_divDiff (p : MvPolynomial (Fin 2) k)
    (z x y w : FreeAlgebra k (Gen ν)) :
    relabelFree e ν (divDiff p z x y w) = divDiff p (relabelFree e ν z) (relabelFree e ν x)
      (relabelFree e ν y) (relabelFree e ν w) := by
  simp [divDiff, map_sum]

theorem relabelFree_finsum :
    relabelFree (k := k) e ν (∑ᶠ s : Seq ν, idemF s) = ∑ᶠ s : Seq (ν.map e), idemF s := by
  rw [map_finsum _ (Set.toFinite _), ← finsum_comp_equiv (relabelSeq e ν)]
  exact finsum_congr fun s => relabelFree_idemF e ν s

attribute [local simp] relabelFree_idemF relabelFree_dotF relabelFree_crossF relabelFree_evalTwo
  relabelFree_divDiff relabelFree_finsum relabelSeq_swap relabelPos_lo relabelPos_hi in
/-- The relations in one labelling go to those in the other. -/
theorem rel_relabelFree {p q : FreeAlgebra k (Gen ν)}
    (h : Rel (fun x y => Q (e x) (e y)) ν p q) :
    Rel Q (ν.map e) (relabelFree e ν p) (relabelFree e ν q) := by
  have hs : ∀ (s : Seq ν) (a : Fin (Multiset.card ν - 1)),
      e (s (lo a)) = relabelSeq e ν s (lo (relabelPair e ν a)) ∧
      e (s (hi a)) = relabelSeq e ν s (hi (relabelPair e ν a)) := fun s a =>
    ⟨by rw [← relabelPos_lo, relabelSeq_apply], by rw [← relabelPos_hi, relabelSeq_apply]⟩
  have heq : ∀ (s : Seq ν) (a b : Fin (Multiset.card ν)),
      relabelSeq e ν s (relabelPos e ν a) = relabelSeq e ν s (relabelPos e ν b) ↔ s a = s b :=
    fun s a b => by rw [relabelSeq_apply, relabelSeq_apply, e.injective.eq_iff]
  unfold Rel at h ⊢
  rcases h with ⟨s, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, s, rfl, rfl⟩ |
    ⟨a, s, rfl, rfl⟩ | ⟨a, b, s, rfl, rfl⟩ | ⟨a, s, h0, rfl, rfl⟩ | ⟨a, s, h0, rfl, rfl⟩ |
    ⟨a, b, s, h0, rfl, rfl⟩ | ⟨a, b, s, h0, h1, rfl, rfl⟩ | ⟨a, s, h0, rfl, rfl⟩ |
    ⟨a, s, h0, rfl, rfl⟩ | ⟨a, s, h0, rfl, rfl⟩ | ⟨a, s, h0, rfl, rfl⟩ |
    ⟨a, b, s, h0, h1, rfl, rfl⟩ | ⟨a, b, s, h0, h1, h2, rfl, rfl⟩
  · exact Or.inl ⟨relabelSeq e ν s, by simp, by simp⟩
  · exact Or.inr <| Or.inl ⟨relabelSeq e ν s, relabelSeq e ν t,
      (relabelSeq e ν).injective.ne hst, by simp, by simp⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨by simp, by simp⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨relabelPos e ν a, relabelSeq e ν s, by simp, by simp⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨relabelPair e ν a, relabelSeq e ν s, by simp, by simp⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨relabelPos e ν a, relabelPos e ν b, relabelSeq e ν s, by simp, by simp⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨relabelPair e ν a, relabelSeq e ν s, by rw [← (hs s a).1, ← (hs s a).2, h0], by simp,
        by simp⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨relabelPair e ν a, relabelSeq e ν s,
        by rw [← (hs s a).1, ← (hs s a).2]; exact e.injective.ne h0, by simp,
        by simp [(hs s a).1, (hs s a).2]⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨relabelPair e ν a, relabelPair e ν b, relabelSeq e ν s, h0, by simp, by simp⟩
  · refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inl ⟨relabelPair e ν a, relabelPos e ν b, relabelSeq e ν s,
        fun h => h0 ((relabelPos e ν).injective h), fun h => h1 ((relabelPos e ν).injective h),
        by simp, by simp⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inl ⟨relabelPair e ν a, relabelSeq e ν s,
        by rw [← (hs s a).1, ← (hs s a).2]; exact e.injective.ne h0, by simp, by simp⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨relabelPair e ν a, relabelSeq e ν s,
        by rw [← (hs s a).1, ← (hs s a).2]; exact e.injective.ne h0, by simp, by simp⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨relabelPair e ν a, relabelSeq e ν s,
        by rw [← (hs s a).1, ← (hs s a).2, h0], by simp, by simp⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨relabelPair e ν a, relabelSeq e ν s, by rw [← (hs s a).1, ← (hs s a).2, h0], by simp,
          by simp⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨relabelPair e ν a, relabelPair e ν b, relabelSeq e ν s, h0, by
          simp only [← relabelPos_lo, ← relabelPos_hi, ne_eq, heq]
          exact h1, by simp, by simp⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
        ⟨relabelPair e ν a, relabelPair e ν b, relabelSeq e ν s, h0,
          by simp only [← relabelPos_lo, ← relabelPos_hi, heq]; exact h1,
          by simp only [← relabelPos_lo, ← relabelPos_hi, ne_eq, heq]; exact h2,
          by simp, by simp [(hs s a).1, (hs s a).2]⟩

/-- The homomorphism between the algebras in the two labellings. -/
def relabel : KLRAlgebra (fun x y => Q (e x) (e y)) ν →ₐ[k] KLRAlgebra Q (ν.map e) :=
  RingQuot.liftAlgHom k ⟨(mk Q).comp (relabelFree e ν),
    fun _ _ h => mk_rel Q (rel_relabelFree e Q ν h)⟩

theorem relabel_mk (p : FreeAlgebra k (Gen ν)) :
    relabel e Q ν (mk _ p) = mk Q (relabelFree e ν p) :=
  RingQuot.liftAlgHom_mkAlgHom_apply k ((mk Q).comp (relabelFree e ν))
    (fun _ _ h => mk_rel Q (rel_relabelFree e Q ν h)) p

theorem relabel_gen (g : Gen ν) :
    relabel e Q ν (mk _ (FreeAlgebra.ι k g)) = mk Q (FreeAlgebra.ι k (relabelGen e ν g)) := by
  rw [relabel_mk, relabelFree, FreeAlgebra.lift_ι_apply]

theorem genDegree_relabel (c : I → I → ℤ) (g : Gen ν) :
    genDegree c (relabelGen e ν g) = genDegree (fun x y => c (e x) (e y)) g := by
  rcases g with s | ⟨a, s⟩ | ⟨a, s⟩
  · rfl
  · change c (relabelSeq e ν s (relabelPos e ν a)) (relabelSeq e ν s (relabelPos e ν a)) = _
    rw [relabelSeq_apply]
    rfl
  · change -c (relabelSeq e ν s (lo (relabelPair e ν a)))
      (relabelSeq e ν s (hi (relabelPair e ν a))) = _
    rw [← relabelPos_lo, ← relabelPos_hi, relabelSeq_apply, relabelSeq_apply]
    rfl

/-- The homomorphism is onto in every degree. -/
theorem map_grading_relabel (c : I → I → ℤ) (n : ℤ) :
    (grading (fun x y => c (e x) (e y)) (fun x y => Q (e x) (e y)) ν n).map
        (relabel e Q ν).toLinearMap = grading c Q (ν.map e) n := by
  rw [grading, grading, Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    refine ⟨l.map (relabelGen e ν), ?_, ?_⟩
    · rw [List.map_map, ← hl]
      exact congrArg List.sum (List.map_congr_left fun g _ => genDegree_relabel e ν c g)
    · rw [AlgHom.toLinearMap_apply, map_list_prod, List.map_map, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun g _ => relabel_gen e Q ν g)
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨l, rfl⟩ : ∃ l', l'.map (relabelGen e ν) = l :=
      ⟨l.map (relabelGen e ν).symm, by simp [List.map_map]⟩
    refine ⟨_, ⟨l, ?_, rfl⟩, ?_⟩
    · rw [← hl, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun g _ => (genDegree_relabel e ν c g).symm)
    · rw [AlgHom.toLinearMap_apply, map_list_prod, List.map_map, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun g _ => relabel_gen e Q ν g)

/-- A positive frame in one labelling gives one in the other. -/
theorem hasPositiveFrame_relabel (c : I → I → ℤ) {μ : Multiset I} (hμ : ∀ i ∈ μ, ∃ j, e j = i)
    (h : ∀ ν : Multiset J, Submodule.HasPositiveFrame
      (grading (fun x y => c (e x) (e y)) (fun x y => Q (e x) (e y)) ν)) :
    Submodule.HasPositiveFrame (grading c Q μ) := by
  have : CanLift I J e fun i => ∃ j, e j = i := ⟨fun _ h => h⟩
  obtain ⟨ν, rfl⟩ := (Multiset.canLift e fun i => ∃ j, e j = i).prf μ hμ
  exact (h ν).map (relabel e Q ν) (map_grading_relabel e Q ν c)

end KLRAlgebra

end
