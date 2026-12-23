import Canon.Lemmas.Bordism.Higher.BoxVertex
import Canon.Lemmas.Bordism.Higher.EmbeddedCopies
import Canon.Lemmas.Bordism.Higher.LoopedBord
import Canon.Lemmas.HigherCat.EdgeImage
import Canon.Lemmas.HigherCat.LoopingSlice
import Canon.Lemmas.FurtherNotions.BordismComparison.LineCoordinate
import Canon.Lemmas.FurtherNotions.BordismComparison.SourceFibre

/-!
# Embedded copies among looped bordisms whose intervals are forgotten

What is embedded in a looped bordism is embedded in the bordism cut along one direction that it
becomes when its first intervals are forgotten. So a functor that sends manifolds and bordisms to
their copies among the bordisms in one direction sends them to their copies among the looped
bordisms, as seen through the map that forgets intervals.

## Main results

* `FurtherNotions.BordismComparison.sendsToEmbeddedCopies_forget`
-/

open CategoryTheory Simplicial Opposite Function
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord FurtherTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.BordismComparison

variable {k l : ℕ} {K : Fin 1 → SimplexCategory}

/-- The looped bordisms without their intervals in the first directions. -/
abbrev forget (k l : ℕ) : LoopedBord k l ⟶ LoopedBord k 0 :=
  (forgetIntervals (1 + k) 1 l).app (1 : ℕ)

/-- The bordism in one direction that a looped bordism becomes. -/
abbrev forgotten (x : ((LoopedBord k l).obj (op K)) _⦋0⦌) :
    (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj (op K)) _⦋0⦌ :=
  ((forget k l).app (op K)).app (op ⦋0⦌) x

/-- Its coordinates, as heights of the looped bordism. -/
abbrev heights (x : ((LoopedBord k l).obj (op K)) _⦋0⦌) : TotalInf (1 + 0) 0 → TotalInf (1 + l) 0 :=
  splitPoint (PBordGamma.intervals (cell x))

variable (x : ((LoopedBord k l).obj (op K)) _⦋0⦌)

/-- The end points of the first and of the last interval in the last direction are kept. -/
theorem intervals_forgotten :
    (∀ s, (PBordGamma.intervals (forgotten x) (Fin.addNat 0 0)).a 0 s =
        (PBordGamma.intervals (cell x) (Fin.addNat 0 l)).a 0 s) ∧
      (∀ s, (PBordGamma.intervals (forgotten x) (Fin.addNat 0 0)).b 0 s =
        (PBordGamma.intervals (cell x) (Fin.addNat 0 l)).b 0 s) ∧
      (∀ s, (PBordGamma.intervals (forgotten x) (Fin.addNat 0 0)).a (Fin.last _) s =
        (PBordGamma.intervals (cell x) (Fin.addNat 0 l)).a (Fin.last _) s) ∧
      ∀ s, (PBordGamma.intervals (forgotten x) (Fin.addNat 0 0)).b (Fin.last _) s =
        (PBordGamma.intervals (cell x) (Fin.addNat 0 l)).b (Fin.last _) s := by
  have h0 := castHom_zero (len_loopIndex_addNat l K 0).symm
  have h1 := castHom_last (len_loopIndex_addNat l K 0).symm
  let I := PBordGamma.intervals (cell x) (Fin.addNat 0 l)
  exact ⟨fun s => congrArg (fun i => I.a i s) h0, fun s => congrArg (fun i => I.b i s) h0,
    fun s => congrArg (fun i => I.a i s) h1, fun s => congrArg (fun i => I.b i s) h1⟩

/-- The midpoints of the first and of the last interval are kept. -/
theorem midpoint_forgotten :
    PBordGamma.midpoint (n := 1 + k) (d := 1 + 0) (forgotten x) (Fin.addNat 0 0) 0 =
        PBordGamma.midpoint (cell x) (Fin.addNat 0 l) 0 ∧
      PBordGamma.midpoint (n := 1 + k) (d := 1 + 0) (forgotten x) (Fin.addNat 0 0) (Fin.last _) =
        PBordGamma.midpoint (cell x) (Fin.addNat 0 l) (Fin.last _) := by
  obtain ⟨h0, h1, h2, h3⟩ := intervals_forgotten x
  unfold PBordGamma.midpoint
  rw [h0, h1, h2, h3]
  exact ⟨rfl, rfl⟩

/-- A map to the looped bordism comes from one to the bordism that it becomes. -/
theorem exists_heights_comp {EM H X : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace H] {I : ModelWithCorners ℝ EM H} [TopologicalSpace X] [ChartedSpace H X]
    {r : ℕ} {g : X → (Fin r → ℝ) × (Fin (1 + l) → ℝ)} {j : X → TotalInf (1 + l) 0}
    (hg : ContMDiff I 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + l) → ℝ)) ∞ g) (hgi : Injective g)
    (hgd : ∀ y, Injective (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + l) → ℝ)) g y))
    (hj : ∀ y, j y = Total.toInf ((g y).1, (g y).2, ExtSimplex.vertex 0))
    (hr : Set.range j ⊆ PBordGamma.total (cell x) 0) :
    ∃ f : X → (Fin (l + r) → ℝ) × (Fin (1 + 0) → ℝ),
      ContMDiff I 𝓘(ℝ, (Fin (l + r) → ℝ) × (Fin (1 + 0) → ℝ)) ∞ f ∧ Injective f ∧
      (∀ y, Injective (mfderiv I 𝓘(ℝ, (Fin (l + r) → ℝ) × (Fin (1 + 0) → ℝ)) f y)) ∧
      heights x ∘ (fun y => Total.toInf ((f y).1, (f y).2, ExtSimplex.vertex 0)) = j := by
  obtain ⟨f, hf, hfg, hfd⟩ := exists_eq_splitPair (I := PBordGamma.intervals (cell x)) hg
    fun y i _ => by
      have h := PBordGamma.total_subset_box (cell x) 0 (j y) (hr ⟨y, rfl⟩) i
      rwa [hj y] at h
  refine ⟨f, hf, Injective.of_comp (f := splitPair _) (hfg ▸ hgi), fun y => hfd y (hgd y),
    funext fun y => ?_⟩
  rw [hj y, ← hfg]
  exact (toInf_splitPair _ _).symm

/-- The part of the bordism that it becomes over a set of last heights. -/
theorem preimage_heights (P : ℝ → Prop) :
    heights x ⁻¹' (PBordGamma.total (cell x) 0 ∩ {y | P (y.2.1 (Fin.addNat 0 l))}) =
      PBordGamma.total (n := 1 + k) (d := 1 + 0) (forgotten x) 0 ∩
        {y | P (y.2.1 (Fin.addNat 0 0))} :=
  Set.ext fun y => and_congr_right fun _ => iff_of_eq (congrArg P (splitPoint_addNat y 0))

/-- The map of heights is injective, so what has its image in a set has it in the preimage. -/
theorem range_eq_preimage {X : Type*} {i : X → TotalInf (1 + 0) 0} {j : X → TotalInf (1 + l) 0}
    (h : heights x ∘ i = j) : Set.range i = heights x ⁻¹' Set.range j := by
  rw [← h, Set.range_comp, Set.preimage_image_eq _ (splitPoint_injective _)]

variable {x} {M N : Unoriented.BordismB.ClosedManifold k}

/-- A closed manifold embedded in a looped bordism is embedded in the bordism that it becomes. -/
theorem exists_isEmbeddedClosedManifold_forgotten {j : M.carrier → TotalInf (1 + l) 0}
    (h : PBordGamma.IsEmbeddedClosedManifold (cell x) M j) :
    ∃ i, PBordGamma.IsEmbeddedClosedManifold (l := 0) (K := op K) (forgotten x) M i ∧
      heights x ∘ i = j := by
  obtain ⟨r, g, hg, hgi, hgd, hj, hr⟩ := h
  obtain ⟨f, hf, hfi, hfd, hfj⟩ := exists_heights_comp x hg hgi hgd hj
    (hr.subset.trans Set.inter_subset_left)
  refine ⟨_, ⟨_, f, hf, hfi, hfd, fun _ => rfl, ?_⟩, hfj⟩
  rw [range_eq_preimage x hfj, hr, (midpoint_forgotten x).1]
  exact preimage_heights x (· = _)

/-- A bordism embedded between the midpoints of a looped bordism is so embedded in the bordism that
it becomes. -/
theorem exists_isEmbeddedBordism_forgotten {W : Unoriented.BordismB M N}
    {j : W.carrier → TotalInf (1 + l) 0}
    (h : PBordGamma.IsEmbeddedBordism (cell x) (Fin.addNat 0 l)
      (PBordGamma.midpoint (cell x) (Fin.addNat 0 l) 0)
      (PBordGamma.midpoint (cell x) (Fin.addNat 0 l) (Fin.last _)) W j) :
    ∃ i, PBordGamma.IsEmbeddedBordism (K := op K) (forgotten x) (Fin.addNat 0 0)
        (PBordGamma.midpoint (n := 1 + k) (d := 1 + 0) (forgotten x) (Fin.addNat 0 0) 0)
        (PBordGamma.midpoint (n := 1 + k) (d := 1 + 0) (forgotten x) (Fin.addNat 0 0) (Fin.last _))
        W i ∧ heights x ∘ i = j := by
  obtain ⟨⟨hlt, -⟩, r, g, hg, hgi, hgd, hj, hr, hin, hout⟩ := h
  obtain ⟨hm₀, hm₁⟩ := midpoint_forgotten x
  obtain ⟨f, hf, hfi, hfd, hfj⟩ := exists_heights_comp x hg hgi hgd hj
    (hr.subset.trans Set.inter_subset_left)
  refine ⟨_, ⟨PBordGamma.midpoint_lt_and_exists_cutInterval (by rw [hm₀, hm₁]; exact hlt.ne), _, f,
    hf, hfi, hfd, fun _ => rfl, ?_, ?_, ?_⟩, hfj⟩
  · rw [range_eq_preimage x hfj, hr, hm₀, hm₁]
    exact preimage_heights x (fun t => _ ≤ t ∧ t ≤ _)
  · refine (range_eq_preimage x (congrArg (· ∘ W.inEnd) hfj)).trans ?_
    rw [hm₀]
    refine (congrArg _ hin).trans ?_
    exact preimage_heights x (· = _)
  · refine (range_eq_preimage x (congrArg (· ∘ W.outEnd) hfj)).trans ?_
    rw [hm₁]
    refine (congrArg _ hout).trans ?_
    exact preimage_heights x (· = _)

/-- Selecting intervals in the last direction keeps the map of heights. -/
theorem heights_map {K' : Fin 1 → SimplexCategory} (f : K' ⟶ K)
    (x : ((LoopedBord k l).obj (op K)) _⦋0⦌) :
    heights (((LoopedBord k l).map f.op).app (op ⦋0⦌) x) = heights x := by
  have h : cell (((LoopedBord k l).map f.op).app (op ⦋0⦌) x) =
      (((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ)).map (loopIndexMap l f).op).app (op ⦋0⦌)
        (cell x) :=
    congrArg (fun t => t.app (op ⦋0⦌) x) (toCell_naturality l _ _ f)
  exact (congrArg (fun q => splitPoint (PBordGamma.intervals q)) h).trans
    (splitPoint_reindex (fun i => (loopIndexMap l f i).toOrderHom) (loopIndexMap_of_lt f))

/-- An arrow has the map of heights of each of its ends. -/
theorem heights_objCell {x : (LoopedBord k l).Obj}
    {a : ((LoopedBord k l).zeroSlice _⦋1⦌) _⦋0⦌} (v : Fin 2)
    (h : ((LoopedBord k l).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) a =
      (LoopedBord k l).objZero x) :
    heights (K := zeroIndex 1) x = heights (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) a :=
  (heights_map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) x).symm.trans
    ((congrArg heights h.symm).trans (heights_map ((consFunctor 0).map
      ((SimplexCategory.const ⦋0⦌ ⦋1⦌ v, 𝟙 (zeroIndex 0)) :
        ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
          (⦋1⦌, zeroIndex 0))) a))

/-- A functor that sends to embedded copies among the bordisms in one direction sends to embedded
copies among the looped bordisms. -/
theorem sendsToEmbeddedCopies_forget {C : Type*} [Category C]
    {E : Unoriented.BordismB.ClosedManifold k ⥤ C} {H : hoCat (LoopedBord k 0) ⥤ C}
    (h : SendsToEmbeddedCopies k 0 E H) :
    SendsToEmbeddedCopies k l E (hoCat.map (forget k l) ⋙ H) := by
  obtain ⟨η, hη⟩ := h
  choose i hi hij using fun (M : Unoriented.BordismB.ClosedManifold k) (x : (LoopedBord k l).Obj)
    (j : M.carrier → TotalInf (1 + l) 0)
    (hj : PBordGamma.IsEmbeddedClosedManifold (LoopedBord.objCell x) M j) =>
      exists_isEmbeddedClosedManifold_forgotten (K := zeroIndex 1) hj
  refine ⟨fun M x j hj => η M (objMap (forget k l) x) _ (hi M x j hj),
    fun M N f x x' a hs ht j j' hM hN hf => ?_⟩
  obtain ⟨hs', ht', hmap⟩ := hoCat.exists_map_homOfEdge_eq (forget k l) a hs ht
  obtain ⟨hm₀, hm₁⟩ := midpoint_forgotten (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) a
  have hinj := splitPoint_injective (PBordGamma.intervals
    (cell (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) a))
  have e₀ := heights_objCell 0 hs
  have e₁ := heights_objCell 1 ht
  refine (hη M N f _ _ _ hs' ht' _ _ (hi M x j hM) (hi N x' j' hN)
    ⟨fun hne => ?_, fun he => ?_⟩).trans (congrArg (fun g =>
        (η M (objMap (forget k l) x) _ (hi M x j hM)).hom ≫ g)
      (congrArg H.map hmap.symm))
  · obtain ⟨W, J, hJ, hin, hout, hW⟩ := hf.1 ((hm₀.symm.trans_ne hne).trans_eq hm₁)
    obtain ⟨I, hI, hIJ⟩ := exists_isEmbeddedBordism_forgotten
      (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) hJ
    refine ⟨W, I, hI, hinj.comp_left ?_, hinj.comp_left ?_, hW⟩
    · exact (congrArg (· ∘ W.inEnd) hIJ).trans (hin.trans ((hij M x j hM).symm.trans
        (congrArg (· ∘ i M x j hM) e₀)))
    · exact (congrArg (· ∘ W.outEnd) hIJ).trans (hout.trans ((hij N x' j' hN).symm.trans
        (congrArg (· ∘ i N x' j' hN) e₁)))
  · obtain ⟨-, e, hje, hfe⟩ := hf.2 (hm₀.symm.trans (he.trans hm₁))
    refine ⟨(isEmbeddedClosedManifold_arrowCell_iff hs').2 (hi M x j hM), e, hinj.comp_left ?_,
      hfe⟩
    exact (congrArg (· ∘ e) ((congrArg (· ∘ i N x' j' hN) e₁).symm.trans (hij N x' j' hN))).trans
      (hje.trans ((congrArg (· ∘ i M x j hM) e₀).symm.trans (hij M x j hM)).symm)

end FurtherNotions.BordismComparison
