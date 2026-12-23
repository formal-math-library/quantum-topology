/-
The differentials and the chain maps of conormal tori from counts of discs.
-/
import Canon.Lemmas.KnotContact.FramedDifferential
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Commuting
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.OfficialDifferential
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.OfficialKinds
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SameDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Windows.Cylinder

/-!
# The algebra of a conormal torus and its maps

A count of the rigid discs of a conormal torus gives the differential of its Legendrian algebra, and
each differential comes from a count.  A count of the discs of a cobordism between two conormal tori
gives a map of the algebras that keeps degrees.  The relations between these counts make the
differential square to zero and the map a chain map.

## Main definitions

* `KnotContact.conormalValue`, `KnotContact.Cobordism.chainMap`: the values of the counts.

## Main results

* `KnotContact.IsFramedDifferential.exists_count`,
  `KnotContact.isSumOverClasses_conormalValue`: differentials and counts.
* `KnotContact.isSemifree_conormalValue`: the differential graded algebra.
* `KnotContact.Cobordism.chainMap_conormalValue`: the chain map.
-/

open ComplementaryLemmas (lineWord)
open scoped LaurentPolynomial

noncomputable section

namespace KnotContact

theorem ReebChord.isPure_toLinkChord {K : SpaceKnot} {p : Space} (c : ReebChord K) :
    (c.toLinkChord p).IsPure :=
  ⟨c.start_mem, c.finish_mem⟩

theorem ReebChord.degree_toLinkChord {K : SpaceKnot} {p : Space} (c : ReebChord K) :
    (c.toLinkChord p).degree = c.degree :=
  dif_pos c.isPure_toLinkChord

/-- The values of a count with the classes of the torus made scalars. -/
private theorem wordFree_value {X Y : Type} {𝒟 : DiscKind X Y} (C : 𝒟.Count) (c : X) :
    wordFree fibreScalar torusScalar (C.toDiscCount.value c) =
      ∑ i : C.toDiscCount.disc c, (fibreScalar ((C.sign i : ℤ) • LaurentPolynomial.T (C.fibre i)) *
        ∏ j, torusScalar (C.arc i j)) •
          (List.ofFn fun j => FreeAlgebra.ι Coefficient (𝒟.chord (C.disc i) j)).prod := by
  rw [DiscCount.value, map_sum]
  exact Finset.sum_congr rfl fun i _ => wordFree_alternatingWord _ _ _ _ _

/-- They have the degrees of the words. -/
private theorem wordFree_value_mem_homog {X Y : Type} {𝒟 : DiscKind X Y} (C : 𝒟.Count) (c : X)
    {deg : Y → ℕ} {n : ℕ} (h : ∀ i : C.index c, ∑ j, deg (𝒟.chord (C.disc i) j) = n) :
    wordFree fibreScalar torusScalar (C.toDiscCount.value c) ∈
      NgDGA.homog Coefficient deg n := by
  rw [wordFree_value]
  refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨List.ofFn (𝒟.chord (C.disc i)), ?_, ?_⟩)
  · rw [List.map_ofFn, List.sum_ofFn]
    exact h i
  · rw [List.map_ofFn]
    rfl

section Torus

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space}
  {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)}

/-- A count of the discs of a conormal torus gives the values of a differential. -/
def conormalValue {hN : IsSeifertNormal K N} {cap : ∀ c : ReebChord K, FramedCapping J c}
    {path : ∀ c, FramedPath K N c} (C : (knotKind hN cap path).Count) (c : ReebChord K) :
    FreeAlgebra Coefficient (ReebChord K) :=
  wordFree fibreScalar torusScalar (C.toDiscCount.value c)

/-- Sums over the classes of rigid discs are a count of discs with words. -/
theorem exists_count_of_isSumOverClasses (hN : IsSeifertNormal K N)
    (cap : ∀ c : ReebChord K, FramedCapping J c) (path : ∀ c, FramedPath K N c)
    (h : ∀ c, IsSumOverClasses (fun D : ConeDisc K J => D.positive = c ∧ D.IsRigid)
      ConeDisc.IsSame (fun D σ m => D.HasFramedSign cap σ ∧ D.HasFramedWeight hN path m)
        lineWord (d c)) : ∃ C : (knotKind hN cap path).Count, d = conormalValue C := by
  choose n D σ m h1 h2 h3 h4 using h
  choose A hA hmA using fun c i => (h1 c i).2.2.1
  refine ⟨{ index c := Fin (n c)
            fintype _ := inferInstance
            disc {c} i := D c i
            sign {c} i := σ c i
            arc {c} i j := Multiplicative.ofAdd (A c i j 0, A c i j 1)
            fibre {c} i := m c i 2
            top_eq i := (h1 _ i).1.1
            isRigid i := (h1 _ i).1.2
            hasSign i := (h1 _ i).2.1
            hasArcs i := ⟨A _ i, m _ i, hA _ i, (h1 _ i).2.2, rfl, rfl⟩
            injective i j hij := h2 _ i j ((ConeDisc.isSame_iff _ _).2 hij)
            exists_isSame E hE := (h3 E.positive E ⟨rfl, hE⟩).imp fun i hi =>
              (ConeDisc.isSame_iff _ _).1 hi.1 }, funext fun c => ?_⟩
  rw [h4, conormalValue, wordFree_value]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (· • lineWord (D c i)) (fibreScalar_mul_prod_torusScalar _ (hmA c i) _).symm

/-- The differential of a conormal torus is a count of discs with words. -/
theorem IsFramedDifferential.exists_count (h : IsFramedDifferential K J d) :
    ∃ (N : ℝ → Space) (hN : IsSeifertNormal K N) (cap : ∀ c : ReebChord K, FramedCapping J c)
      (path : ∀ c, FramedPath K N c) (C : (knotKind hN cap path).Count), d = conormalValue C := by
  obtain ⟨-, N, hN, cap, path, h⟩ := h
  exact ⟨N, hN, cap, path, exists_count_of_isSumOverClasses hN cap path h⟩

variable {hN : IsSeifertNormal K N} {cap : ∀ c : ReebChord K, FramedCapping J c}
  {path : ∀ c, FramedPath K N c} (C : (knotKind hN cap path).Count)

/-- Such a count is a sum over the classes of discs, where equal rigid discs have equal signs. -/
theorem isSumOverClasses_conormalValue (hsign : ∀ D E : ConeDisc K J, D.IsRigid →
      D.IsSame E → ∀ σ, D.HasFramedSign cap σ → E.HasFramedSign cap σ) (c : ReebChord K) :
    IsSumOverClasses (fun D : ConeDisc K J => D.positive = c ∧ D.IsRigid) ConeDisc.IsSame
      (fun D σ m => D.HasFramedSign cap σ ∧ D.HasFramedWeight hN path m) lineWord
        (conormalValue C c) := by
  let := C.fintype c
  choose A m hA hm hw hf using fun D : C.index c => C.hasArcs D
  let e := (Fintype.equivFin (C.index c)).symm
  refine ⟨_, fun i => C.disc (e i), fun i => C.sign (e i), fun i => m (e i),
    fun i => ⟨⟨C.top_eq _, C.isRigid _⟩, C.hasSign _, hm _⟩,
    fun i j hij => e.injective (C.injective _ _ ((ConeDisc.isSame_iff _ _).1 hij)),
    fun E hE => ?_, ?_⟩
  · obtain ⟨rfl, hE⟩ := hE
    obtain ⟨D, hD⟩ : ∃ D : C.index E.positive, (knotKind hN cap path).IsSame (C.disc D) E :=
      C.exists_isSame E hE
    have hD' := (ConeDisc.isSame_iff _ _).2 hD
    refine ⟨e.symm D, ?_⟩
    simp only [e.apply_symm_apply]
    exact ⟨hD', hsign _ _ (C.isRigid D) hD' _ (C.hasSign D),
      ContactCurves.ConormalDGA.hasFramedWeight_of_isSame hD' (hm D)⟩
  · rw [conormalValue, wordFree_value]
    refine (Equiv.sum_comp e fun i : C.index c => (fibreScalar ((C.sign i : ℤ) •
      LaurentPolynomial.T (C.fibre i)) * ∏ j, torusScalar (C.arc i j)) •
        lineWord (C.disc i)).symm.trans (Finset.sum_congr rfl fun i _ => congrArg (· • _) ?_)
    obtain ⟨⟨A', hA', hsum⟩, -⟩ := hm (e i)
    rw [hw, hf]
    refine fibreScalar_mul_prod_torusScalar _ ?_ _
    rwa [hasArcClasses_eq _ (hA (e i)) hA']

/-- **The Legendrian algebra of a conormal torus is a differential algebra**, when the count of its
discs squares to zero. -/
theorem isSemifree_conormalValue
    (h : ∀ c, wordDer ReebChord.degree C.toDiscCount.value (C.toDiscCount.value c) = 0) :
    Windows.IsSemifree ReebChord.degree (conormalValue C) := by
  have hdeg {c : ReebChord K} (i : C.index c) :
      c.degree = ∑ j, ((C.disc i).negative j).degree + 1 :=
    (congrArg ReebChord.degree (C.top_eq i)).symm.trans (C.isRigid i)
  refine ⟨fun c => wordFree_value_mem_homog C c fun i => ?_, fun c hc => ?_, fun c => ?_⟩
  · rw [hdeg i, Nat.add_sub_cancel]
    rfl
  · have : IsEmpty (C.toDiscCount.disc c) := ⟨fun i => by simp [hdeg i] at hc⟩
    rw [conormalValue, wordFree_value, Finset.univ_eq_empty, Finset.sum_empty]
  · refine (wordFree_wordDer _ _ _ _ _).symm.trans ?_
    rw [h, map_zero]

end Torus

namespace Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}

/-- The discs of a cobordism between two conormal tori, for the operators and framed paths at the
chords of both. -/
abbrev knotKind (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (W : C.ArcRule)
    (cap₁ : ∀ c : ReebChord K₁, FramedCapping J₁ c)
    (cap₀ : ∀ c : ReebChord K₀, FramedCapping J₀ c) : DiscKind (ReebChord K₁) (ReebChord K₀) :=
  C.kind W (ReebChord.toLinkChord p₁) (ReebChord.toLinkChord p₀) (fun c => (cap₁ c).toEndOperator)
    fun c => (cap₀ c).toEndOperator

variable {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {W : C.ArcRule}
    {cap₁ : ∀ c : ReebChord K₁, FramedCapping J₁ c}
    {cap₀ : ∀ c : ReebChord K₀, FramedCapping J₀ c}

/-- The map of the Legendrian algebras that a count of the discs of a cobordism gives. -/
def chainMap (F : (C.knotKind W cap₁ cap₀).Count) :
    FreeAlgebra Coefficient (ReebChord K₁) →ₐ[Coefficient] FreeAlgebra Coefficient (ReebChord K₀) :=
  FreeAlgebra.lift Coefficient fun c => wordFree fibreScalar torusScalar (F.toDiscCount.value c)

/-- The map keeps degrees. -/
theorem chainMap_ι_mem_homog (F : (C.knotKind W cap₁ cap₀).Count) (c : ReebChord K₁) :
    chainMap F (FreeAlgebra.ι Coefficient c) ∈
      NgDGA.homog Coefficient ReebChord.degree c.degree := by
  rw [chainMap, FreeAlgebra.lift_ι_apply]
  refine wordFree_value_mem_homog F c fun i => ?_
  have h1 : (ReebChord.toLinkChord p₁ ((C.knotKind W cap₁ cap₀).top (F.disc i))).degree =
      ∑ j, (ReebChord.toLinkChord p₀ ((C.knotKind W cap₁ cap₀).chord (F.disc i) j)).degree :=
    F.isRigid i
  simpa only [ReebChord.degree_toLinkChord, F.top_eq] using h1.symm

/-- **The map is a chain map**, when the counts are related so. -/
theorem chainMap_conormalValue {N₁ N₀ : ℝ → Space} {hN₁ : IsSeifertNormal K₁ N₁}
    {hN₀ : IsSeifertNormal K₀ N₀} {path₁ : ∀ c, FramedPath K₁ N₁ c}
    {path₀ : ∀ c, FramedPath K₀ N₀ c} (F : (C.knotKind W cap₁ cap₀).Count)
    (C₁ : (KnotContact.knotKind hN₁ cap₁ path₁).Count)
    (C₀ : (KnotContact.knotKind hN₀ cap₀ path₀).Count) (c : ReebChord K₁)
    (h : wordHom F.toDiscCount.value (C₁.toDiscCount.value c) =
      wordDer ReebChord.degree C₀.toDiscCount.value (F.toDiscCount.value c)) :
    chainMap F (conormalValue C₁ c) = NgDGA.signedDer ReebChord.degree (conormalValue C₀)
      (chainMap F (FreeAlgebra.ι Coefficient c)) := by
  refine (wordFree_wordHom _ _ _ _).symm.trans ?_
  rw [h, wordFree_wordDer, chainMap, FreeAlgebra.lift_ι_apply]
  rfl

end Cobordism

end KnotContact
