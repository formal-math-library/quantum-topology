/-
Systems of a surface diagram with equal signs at the complex structure have equal outer groups.
-/
import Canon.Lemmas.FurtherNotions.InducedSystem.Proofs.InducedGroups

/-!
# The outer groups are read at the complex structure

On a nice picture of an admissible surface diagram the signed counts between outer generators, near
the complex structure, are sums of the signs of disks holomorphic for this structure.  So two
systems of orientations, for any two data, that give these disks the same signs have the same groups
of the outer structures.

## Main results

* `FurtherNotions.InducedSystem.exists_equal_outer_counts`: the counts.
* `FurtherNotions.InducedSystem.holdsForGenericPath_outer_of_signs`: the groups.
-/

open scoped Manifold ContDiff
open Set Filter HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace FarFloer.Sutured

noncomputable section

namespace FurtherNotions.InducedSystem

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {C : SurfaceCut D.Surface} {T₁ T₂ : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
  {or₁ : T₁.Orientations} {or₂ : T₂.Orientations} (ha : D.IsAdaptedTo C S)
  (hpic : Nonempty D.Generator → Nonempty (D.NicePicture C)) (hD : D.IsAdmissible)
  (hs : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y),
    x ∈ outerGenerators S D →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.size → ℂ) (complexStructurePath D.SymProduct) _ _ _ _ φ, ∀ ε,
      or₁.HasDiskSign (complexStructurePath D.SymProduct) φ {v | IsTranslate u v} ε →
        or₂.HasDiskSign (complexStructurePath D.SymProduct) φ {v | IsTranslate u v} ε)

include ha hpic hD hs

/-- **Equal counts.**  Two systems with equal signs at the complex structure have, at some paths
with given generic properties, equal signed counts between outer generators. -/
theorem exists_equal_outer_counts {P₁ : T₁.Path → Prop} (h₁ : T₁.HoldsForGenericPath P₁)
    {P₂ : T₂.Path → Prop} (h₂ : T₂.HoldsForGenericPath P₂) :
    ∃ J₁ J₂, P₁ J₁ ∧ P₂ J₂ ∧ ∀ x ∈ outerGenerators S D, ∀ y ∈ outerGenerators S D,
      or₁.signedCount J₁.1 x y (D.IsCounted x y) = or₂.signedCount J₂.1 x y (D.IsCounted x y) := by
  by_cases hcase : Nonempty D.Generator ∧ 0 < D.size
  swap
  · obtain ⟨J₁, -, -, hJ₁, -⟩ :=
      h₁.exists_near (Q := fun _ => True) (Eventually.of_forall fun _ => trivial)
    obtain ⟨J₂, -, -, hJ₂, -⟩ :=
      h₂.exists_near (Q := fun _ => True) (Eventually.of_forall fun _ => trivial)
    have hzero : ∀ {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} (or : T.Orientations)
        (J : T.Path) (x y : D.Generator), or.signedCount J.1 x y (D.IsCounted x y) = 0 :=
      fun or J x y => finsum_eq_zero_of_forall_eq_zero fun φ => if_neg
        (D.not_isCounted_of_size_eq_zero (Nat.eq_zero_of_not_pos fun h => hcase ⟨⟨x⟩, h⟩) _ _ φ)
    exact ⟨J₁, J₂, hJ₁, hJ₂, fun x _ y _ => (hzero or₁ J₁ x y).trans (hzero or₂ J₂ x y).symm⟩
  obtain ⟨hgen, h⟩ := hcase
  obtain ⟨N⟩ := hpic hgen
  have : Finite D.Generator := finite_generator
  obtain ⟨hedge, hfree⟩ := freeEdge_facts N ha
  have hout : ∀ t : ↥(outerGenerators S D) × ↥(outerGenerators S D), ∀ p,
      p ∈ points t.1.1.1 ∨ p ∈ points t.2.1.1 →
        N.surfacePair.proj p ∉ closure (N.inclusion '' C.region) := fun t p hp hc =>
    hp.elim (fun hp => (mem_outerGenerators_iff_forall ha _).1 t.1.2 p hp (N.mem_bounded_iff.1 hc))
      fun hp => (mem_outerGenerators_iff_forall ha _).1 t.2.2 p hp (N.mem_bounded_iff.1 hc)
  obtain ⟨Q₁, hQ₁, hσ₁⟩ := exists_polygonSigns (E := D) (L := N.surfacePair) (hd := rfl)
    (fun _ => rfl) (fun _ => rfl) hedge (Or.inr N.injective_surfacePair) hfree hD h or₁
  obtain ⟨Q₂, hQ₂, hσ₂⟩ := exists_polygonSigns (E := D) (L := N.surfacePair) (hd := rfl)
    (fun _ => rfl) (fun _ => rfl) hedge (Or.inr N.injective_surfacePair) hfree hD h or₂
  choose σ₁ hc₁ hs₁ using fun t => hσ₁ t.1.1 t.2.1 t.1.1.1 t.2.1.1 rfl rfl (hout t)
  choose σ₂ hc₂ hs₂ using fun t => hσ₂ t.1.1 t.2.1 t.1.1.1 t.2.1.1 rfl rfl (hout t)
  obtain ⟨J₁, L₁, hL₁, ⟨hP₁, hJ₁⟩, hR₁⟩ := (h₁.and hQ₁).exists_near (eventually_all.2 hc₁)
  obtain ⟨J₂, L₂, hL₂, ⟨hP₂, hJ₂⟩, hR₂⟩ := (h₂.and hQ₂).exists_near (eventually_all.2 hc₂)
  refine ⟨J₁, J₂, hP₁, hP₂, fun x hx y hy => (hR₁ (⟨x, hx⟩, ⟨y, hy⟩) J₁ hL₁ hJ₁).trans
    (Eq.trans (finsum_mem_congr rfl fun f hf => ?_) (hR₂ (⟨x, hx⟩, ⟨y, hy⟩) J₂ hL₂ hJ₂).symm)⟩
  obtain ⟨φ, u, -, hφf, hu⟩ := exists_disc_of_mem_indexOneDomains (E := D) (L := N.surfacePair)
    (hd := rfl) (fun _ => rfl) (fun _ => rfl) (x := x) (y := y) rfl rfl (hout (⟨x, hx⟩, ⟨y, hy⟩))
    hedge (Or.inr N.injective_surfacePair) hfree h hf
  exact Orientation.hasDiskSign_unique or₂
    (hs x y φ hx u hu _ (hs₁ (⟨x, hx⟩, ⟨y, hy⟩) f hf φ u hφf hu))
    (hs₂ (⟨x, hx⟩, ⟨y, hy⟩) f hf φ u hφf hu)

/-- **Equal outer groups.**  A group of an outer structure for generic paths of one system is one of
the other, if the two have equal signs at the complex structure. -/
theorem holdsForGenericPath_outer_of_signs (hγ : γ.IsBalanced) {s : γ.Spinc} (hO : S.IsOuter s)
    {G : ModuleCat.{0} ℤ}
    (hG : T₁.HoldsForGenericPath fun J => Nonempty (T₁.spincHomology J or₁ s ≃+ G)) :
    T₂.HoldsForGenericPath fun J => Nonempty (T₂.spincHomology J or₂ s ≃+ G) := by
  have : Finite D.Generator := finite_generator
  obtain ⟨A₂, B₂, hAB⟩ :=
    StatementNotions.SuturedFloer.exists_isSuturedFloerHomology_of_orientations hγ hD or₂
  obtain ⟨J₁, J₂, ⟨g⟩, ⟨-, b₂⟩, hJ⟩ := exists_equal_outer_counts ha hpic hD hs hG hAB.2
  obtain ⟨f⟩ : Nonempty (T₂.spincHomology J₂ or₂ s ≃+ T₁.spincHomology J₁ or₁ s) :=
    nonempty_signedHomology_addEquiv_of_counts or₂ or₁ (Equiv.refl _) fun x y =>
      hJ x.1 ((mem_outerGenerators_iff x.2).2 hO) y.1 ((mem_outerGenerators_iff y.2).2 hO)
  obtain ⟨g₂⟩ := b₂ s
  refine hAB.2.mono fun J ⟨_, b⟩ => ?_
  obtain ⟨g'⟩ := b s
  exact ⟨g'.trans (g₂.symm.trans (f.trans g))⟩

end FurtherNotions.InducedSystem

end
