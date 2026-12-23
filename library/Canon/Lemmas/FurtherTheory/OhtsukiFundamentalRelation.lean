/-
The fundamental relation between alternating sums of surgeries on algebraically split links.
-/
import Canon.Lemmas.Manifold3.AlgebraicallySplitFiltration
import Canon.WRT.LinkTrace

/-!
# The fundamental relation

Let `L` be an algebraically split unit-framed link in an integral homology sphere `M` and let `K`
be any of its components.  With `M_K` the result of the surgery on `K`, the complement of `K` lies
in `M_K`, so the other components form a framed link there too.  It is algebraically split with
the same framings, and the alternating sum of `L` is that of the other components in `M` minus
that of the other components in `M_K`.

## Main results

* `FurtherTheory.exists_stage_of_isLinkBracket`: the relation, with the map of the complement of
  the distinguished component into the surgered manifold.
-/

open Set Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

variable {R : Type*} [CommRing R] {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}

/-- The permutation which sends the last index to `K` and keeps the order of the others. -/
def lastTo (K : Fin (d + 1)) : Equiv.Perm (Fin (d + 1)) :=
  (finSuccEquiv' (Fin.last d)).trans (finSuccEquiv' K).symm

/-- A sum over the subsets of `Fin (d + 1)`, split by the membership of one index. -/
theorem sum_finset_fin_succAbove {A : Type*} [AddCommMonoid A] (K : Fin (d + 1))
    (f : Finset (Fin (d + 1)) → A) :
    ∑ s : Finset (Fin (d + 1)), f s =
      ∑ s : Finset (Fin d), f (s.map K.succAboveEmb) +
        ∑ s : Finset (Fin d), f (insert K (s.map K.succAboveEmb)) := by
  have h1 : ∀ i : Fin d, lastTo K i.castSucc = K.succAbove i := fun i => by
    simp [lastTo, ← Fin.succAbove_last]
  have h2 : lastTo K (Fin.last d) = K := by simp [lastTo]
  have h3 : ∀ s : Finset (Fin d),
      (s.map Fin.castSuccEmb).map (lastTo K).toEmbedding = s.map K.succAboveEmb := fun s => by
    rw [Finset.map_map]
    congr 1
    ext i
    simp [h1]
  rw [← (lastTo K).finsetCongr.sum_comp f, Finset.sum_finset_fin_succ]
  simp only [Equiv.finsetCongr_apply, Finset.map_insert, h3, Equiv.coe_toEmbedding, h2]

/-- The cores of the solid torus of one component are that component. -/
theorem tubeCores_singleton {n : ℕ} {L : Knot.Link (𝓡 3) M.carrier n} (T : Knot.Tube L)
    (K : Fin n) :
    Clasper.GraphClasper.tubeCores (fun i : (({K} : Finset (Fin n)) : Type) => T i) =
      Set.range (L K) := by
  ext p
  constructor
  · intro hp
    obtain ⟨⟨i, hi⟩, t, ht⟩ := mem_iUnion.1 hp
    obtain rfl := Finset.mem_singleton.1 hi
    exact ⟨t, (T.core _ t).symm.trans ht⟩
  · rintro ⟨t, rfl⟩
    exact mem_iUnion.2 ⟨⟨K, Finset.mem_singleton_self K⟩, t, T.core K t⟩

/-- **The fundamental relation.**  For an algebraically split unit-framed link `L` in an integral
homology sphere `M` with a distinguished component `K`, there are the result `M'` of the surgery
on `K` and the orientation-preserving embedding `j` of the complement of `K` in it, such that the
images under `j` of the other solid tori form an algebraically split link with the same framings,
and the alternating sum of `L` is that of the other components in `M` minus that of their images
in `M'`. -/
theorem exists_stage_of_isLinkBracket {L : Knot.Link (𝓡 3) M.carrier (d + 1)} {T : Knot.Tube L}
    (hL : IsAlgebraicallySplit L) (hT : T.HasUnitFraming) (K : Fin (d + 1))
    {x : HomologySphereClass →₀ R} (h : IsLinkBracket R T x) :
    ∃ (M' : BordismB.ClosedOrientedManifold 3) (j : M.carrier → M'.carrier)
      (L' : Knot.Link (𝓡 3) M'.carrier d) (T' : Knot.Tube L')
      (x₁ x₂ : HomologySphereClass →₀ R),
      IsIntegralHomologySphere (𝓡 3) M'.carrier ∧
      Clasper.IsTubeSurgery M.orientation (fun i : (({K} : Finset (Fin (d + 1))) : Type) => T i)
        M'.orientation ∧
      (∀ p ∉ Set.range (L K), ContMDiffAt (𝓡 3) (𝓡 3) ∞ j p ∧
        M.orientation.PreservesAt M'.orientation j p) ∧
      InjOn j (Set.range (L K))ᶜ ∧
      (∀ i, T' i = j ∘ T (K.succAbove i)) ∧
      (∀ i k, T.HasFraming (K.succAbove i) k → T'.HasFraming i k) ∧
      IsAlgebraicallySplit L' ∧ T'.HasUnitFraming ∧
      IsLinkBracket R (T.sublink K.succAboveEmb) x₁ ∧ IsLinkBracket R T' x₂ ∧ x = x₁ - x₂ := by
  classical
  obtain ⟨hM, hlk⟩ := hL
  obtain ⟨ε, hε⟩ := hT
  obtain ⟨W, hW, hS, hx⟩ := h
  have := hM.2.2.2.2.1
  have : PathConnectedSpace M.carrier :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M.carrier
  obtain ⟨j, hjs, hjinj, hstage⟩ := (hS {K}).exists_stage
  simp only [tubeCores_singleton] at hjs hjinj
  have hV : ∀ i p, T (K.succAboveEmb i) p ∈ (Set.range (L K))ᶜ := fun i p ⟨t, ht⟩ => by
    rw [← T.core] at ht
    exact K.succAbove_ne i (T.injective ht).1.symm
  obtain ⟨L', T', hT'⟩ := Clasper.exists_tube_comp (N₁ := (W {K}).carrier) T
    K.succAboveEmb (j := j) hV (fun y hy => (hjs y hy).1) hjinj
    fun y hy => (SurgeryData.bijective_mfderiv_of_preservesAt (hjs y hy).2).1
  have hL' : ∀ i t, L' i t = j (L (K.succAbove i) t) := fun i t => by
    rw [← T'.core, hT', Function.comp_apply, Fin.coe_succAboveEmb, T.core]
  have hXV : ∀ a : Fin d, ∀ y : L.complementOf {K.succAbove a, K},
      (y : M.carrier) ∉ Set.range (L K) := fun a y ⟨t, ht⟩ =>
    (L.mem_complementOf _ _).1 y.2 K (by simp) t ht
  have hrange : ∀ (a : Fin d) (y : L.complementOf {K.succAbove a, K}),
      j y ∈ (Set.range (L' a))ᶜ := fun a y ⟨t, ht⟩ => by
    rw [hL'] at ht
    refine (L.mem_complementOf _ _).1 y.2 _ (Finset.mem_insert_self _ _) t
      (hjinj ?_ (hXV a y) ht)
    rw [← T.core]
    exact hV a _
  let jm : ∀ a : Fin d, C(L.complementOf {K.succAbove a, K}, ↥(Set.range (L' a))ᶜ) := fun a =>
    ⟨fun y => ⟨j y, hrange a y⟩, Continuous.subtype_mk
      (continuous_iff_continuousAt.2 fun y : L.complementOf {K.succAbove a, K} =>
        (hjs y.1 (hXV a y)).1.continuousAt.comp continuous_subtype_val.continuousAt) _⟩
  have hframe : ∀ i k, T.HasFraming (K.succAbove i) k → T'.HasFraming i k := fun i k hk => by
    have hmem : ∀ t, ∀ {w : ℂ}, w ≠ 0 →
        T (K.succAbove i) (t, w) ∈ L.complementOf {K.succAbove i, K} := fun t w hw =>
      T.apply_mem_complementOf_of_ne_zero _ _ t hw
    let x₀ : L.complementOf {K.succAbove i, K} :=
      ⟨T (K.succAbove i) (0, 1), hmem 0 one_ne_zero⟩
    let par : Path x₀ x₀ :=
      { toFun := fun s => ⟨T (K.succAbove i) (2 * Real.pi * s, 1), hmem _ one_ne_zero⟩
        continuous_toFun := Continuous.subtype_mk ((T.continuous _).comp (by fun_prop)) _
        source' := Subtype.ext (by simp [x₀])
        target' := Subtype.ext (by simpa [x₀] using T.periodic (K.succAbove i) 0 1) }
    let mer : Path x₀ x₀ :=
      { toFun := fun s => ⟨T (K.succAbove i) (0, Complex.exp (2 * Real.pi * s * Complex.I)),
          hmem _ (Complex.exp_ne_zero _)⟩
        continuous_toFun := Continuous.subtype_mk ((T.continuous _).comp (by fun_prop)) _
        source' := Subtype.ext (by simp [x₀])
        target' := Subtype.ext (by simp [x₀, Complex.exp_two_pi_mul_I]) }
    exact FundamentalGroup.abelianization_fromPath_eq_zpow_of_map (jm i) (p₁ := par) (p₂ := mer)
      (fun s => Subtype.ext (congrFun (hT' i) _)) (fun s => Subtype.ext (congrFun (hT' i) _))
      (T.abelianization_parallel_eq_zpow_of_pair hM M.orientation
        (K.succAbove_ne i).symm (hlk _ _ _) hk par mer (fun s => rfl) fun s => rfl)
  refine ⟨W {K}, j, L', T',
    ∑ s : Finset (Fin d), (-1 : R) ^ s.card •
      Finsupp.single (HomologySphereClass.mk (W (s.map K.succAboveEmb)) (hW _)) 1,
    ∑ s : Finset (Fin d), (-1 : R) ^ s.card • Finsupp.single (HomologySphereClass.mk
      (W (insert K (s.map K.succAboveEmb))) (hW _)) 1,
    hW _, hS _, hjs, hjinj, hT', hframe, ⟨hW _, fun i k hik => ?_⟩,
    ⟨fun i => ε (K.succAbove i), fun i => hframe i _ (hε _)⟩,
    ⟨fun s => W (s.map K.succAboveEmb), fun s => hW _, fun s => ?_, rfl⟩,
    ⟨fun s => W (insert K (s.map K.succAboveEmb)), fun s => hW _, fun s => ?_, rfl⟩, ?_⟩
  · -- the new link is algebraically split
    have hmem : ∀ t, L (K.succAbove k) t ∈ L.complementOf {K.succAbove i, K} := fun t => by
      rw [← T.core]
      refine T.apply_mem_complementOf ?_ _
      simp [hik.symm, K.succAbove_ne, K.succAbove_right_inj]
    let x₀ : L.complementOf {K.succAbove i, K} := ⟨L (K.succAbove k) 0, hmem 0⟩
    let core : Path x₀ x₀ :=
      { toFun := fun s => ⟨L (K.succAbove k) (2 * Real.pi * s), hmem _⟩
        continuous_toFun :=
          Continuous.subtype_mk ((L.contMDiff _).continuous.comp (by fun_prop)) _
        source' := Subtype.ext (by simp [x₀])
        target' := Subtype.ext (by simpa [x₀] using L.periodic (K.succAbove k) 0) }
    exact FundamentalGroup.abelianization_fromPath_eq_one_of_map (jm i) (p := core)
      (fun s => Subtype.ext (hL' k _))
      (T.abelianization_component_eq_one_of_pair hM M.orientation
        (Fin.succAbove_right_injective.ne hik) (K.succAbove_ne k).symm (hlk _ _ _)
        (hlk _ _ _) core fun s => rfl)
  · -- the surgeries on the sublinks without the distinguished component
    exact (Clasper.isTubeSurgery_reindex_iff
      (κ := fun i : ((s.map K.succAboveEmb : Finset (Fin (d + 1))) : Type) => T i)
      (Equiv.ofBijective (fun i : ↥s => ⟨K.succAbove i.1, Finset.mem_map_of_mem _ i.2⟩)
        ⟨fun a b h => Subtype.ext (Fin.succAbove_right_injective (congrArg Subtype.val h)),
          fun ⟨c, hc⟩ => by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hc
            exact ⟨⟨a, ha⟩, rfl⟩⟩)).2 (hS _)
  · -- the surgeries on the sublinks of the new link
    let g : (({K} : Finset (Fin (d + 1))) : Type) ⊕ ↥s →
        ((insert K (s.map K.succAboveEmb) : Finset (Fin (d + 1))) : Type) :=
      Sum.elim
        (fun i => ⟨i.1, by rw [Finset.mem_singleton.1 i.2]; exact Finset.mem_insert_self _ _⟩)
        (fun i => ⟨K.succAbove i.1, Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ i.2)⟩)
    have hg : Function.Bijective g := by
      refine ⟨?_, fun c => ?_⟩
      · rintro (⟨a, ha⟩ | a) (⟨b, hb⟩ | b) h <;> have h' := congrArg Subtype.val h <;>
          simp only [g, Sum.elim_inl, Sum.elim_inr] at h'
        · exact congrArg Sum.inl (Subtype.ext h')
        · exact absurd (h'.symm.trans (Finset.mem_singleton.1 ha)) (K.succAbove_ne _)
        · exact absurd (h'.trans (Finset.mem_singleton.1 hb)) (K.succAbove_ne _)
        · exact congrArg Sum.inr (Subtype.ext (Fin.succAbove_right_injective h'))
      · obtain ⟨c, hc⟩ := c
        rcases Finset.mem_insert.1 hc with rfl | hc'
        · exact ⟨Sum.inl ⟨_, Finset.mem_singleton_self _⟩, rfl⟩
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hc'
          exact ⟨Sum.inr ⟨a, ha⟩, rfl⟩
    rw [show (fun i : ↥s => T' i) = fun i : ↥s => j ∘ T (K.succAbove i.1) from
      funext fun i => hT' i]
    refine hstage _ ?_
    rw [show Sum.elim (fun i : (({K} : Finset (Fin (d + 1))) : Type) => T i)
        (fun i : ↥s => T (K.succAbove i.1)) = fun q => T (g q) from
      funext fun q => by rcases q with q | q <;> rfl]
    exact (Clasper.isTubeSurgery_reindex_iff
      (κ := fun i : ((insert K (s.map K.succAboveEmb) : Finset (Fin (d + 1))) : Type) => T i)
      (Equiv.ofBijective g hg)).2 (hS _)
  · rw [hx, sum_finset_fin_succAbove K, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_map]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_insert_of_notMem (by simp [K.succAbove_ne]), Finset.card_map,
        pow_succ, mul_neg_one, neg_smul]

end FurtherTheory

end
