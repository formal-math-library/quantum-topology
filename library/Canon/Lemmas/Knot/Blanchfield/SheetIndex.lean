/-
Intersection numbers over the sphere of chains lifted along a sheet of a covering.
-/
import Canon.Lemmas.Knot.Blanchfield.CrossingIndex
import Canon.Lemmas.Knot.Blanchfield.SpaceIndex
import Canon.Lemmas.SingularHomology.LoopChain

/-!
# Intersection numbers of chains lifted along a sheet

For a 1-cycle the intersection number with a 2-chain is additive in the 2-chain, and does not
change when the cycle moves by a boundary off the boundary of the 2-chain.  On a sheet `s` of a covering, which misses its
translates, the intersection numbers are those downstairs, and those with translates vanish.

## Main results

* `Knot.crossingIndex_sum_right`: additivity over finite sums.
* `Knot.crossingIndex_eq_of_homologous`: invariance.
* `Knot.crossingIndex_pushOff_eq`: 2-chains bounded by a push-off and given curves.
* `Knot.crossingIndex_translate_sheet`, `Knot.crossingIndex_translate_collar`: the chains of a
  sheet, of its translates and of a lifted collar.
-/

open CategoryTheory Simplicial Opposite Set Metric

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The image of the chain of a curve. -/
theorem singularChainPush_loopChain (f : C(X, Y)) (c : C(Circle, X)) :
    singularChainPush 1 f (loopChain c) = loopChain (f.comp c) :=
  lmapDomain_loopChain f c

/-- A curve and a combination of curves in a set make a chain of the set. -/
theorem loopChain_sub_sum_mem {ι : Type*} [Fintype ι] {S : Set X} (cc : C(Circle, X))
    (e : ι → C(Circle, X)) (col : ι → ℤ) (hcc : ∀ z, cc z ∈ S) (he : ∀ m z, e m z ∈ S) :
    loopChain cc - ∑ m, col m • loopChain (e m) ∈ singularChainsIn X S 1 :=
  Submodule.sub_mem _ (singularChainsIn_mono (range_subset_iff.2 hcc) 1 (loopChain_mem_range cc))
    (Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _
      (singularChainsIn_mono (range_subset_iff.2 (he m)) 1 (loopChain_mem_range (e m))))

end AlgebraicTopology

open AlgebraicTopology

namespace Knot

variable {E X Y : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y] [T2Space E]
  [T2Space X] [T2Space Y] (π : C(E, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  (hπ : IsLocallyInjective π) {α : singularChain E 1}

/-- The intersection number with a cycle is additive over finite sums. -/
theorem crossingIndex_sum_right {ι : Type*} (S : Finset ι) (f : ι → singularChain E 2)
    (hα : singularChainBoundary E 1 α = 0)
    (h : ∀ i ∈ S, ChainsDisjoint α (singularChainBoundary E 2 (f i))) :
    crossingIndex π hπ α (∑ i ∈ S, f i) = ∑ i ∈ S, crossingIndex π hπ α (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact crossingIndex_eq_zero_of_disjoint π hπ ChainsDisjoint.zero_left.symm
  | insert a S ha ih =>
    have hS : ChainsDisjoint α (singularChainBoundary E 2 (∑ i ∈ S, f i)) := by
      rw [map_sum]
      exact Finset.sum_induction _ (ChainsDisjoint α) (fun _ _ => ChainsDisjoint.add_right)
        ChainsDisjoint.zero_left.symm fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, crossingIndex_add_right π hπ
      (by rw [hα]; exact ChainsDisjoint.zero_left) (h a (Finset.mem_insert_self a S))
      (by rw [hα]; exact ChainsDisjoint.zero_left) hS,
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

/-- The intersection number does not change when the cycle moves by a boundary off the boundary
of the 2-chain. -/
theorem crossingIndex_eq_of_homologous {α' : singularChain E 1} {A σ : singularChain E 2}
    (hα : singularChainBoundary E 1 α = 0)
    (hA : singularChainBoundary E 2 A = α' - α)
    (hd : ChainsDisjoint A (singularChainBoundary E 2 σ))
    (h : ChainsDisjoint α (singularChainBoundary E 2 σ)) :
    crossingIndex π hπ α' σ = crossingIndex π hπ α σ := by
  have hb : ChainsDisjoint (singularChainBoundary E 2 A) (singularChainBoundary E 2 σ) :=
    hd.boundary_left
  have hz : crossingIndex π hπ (singularChainBoundary E 2 A) σ = 0 := by
    rw [crossingIndex_boundary_symm π hπ hb]
    exact crossingIndex_eq_zero_of_disjoint π hπ hd.symm
  conv_lhs => rw [← sub_add_cancel α' α, ← hA]
  rw [crossingIndex_add_left π hπ
    (by rw [Manifold.singularChainBoundary_boundary_eq_zero]; exact ChainsDisjoint.zero_left) hb
    (by rw [hα]; exact ChainsDisjoint.zero_left) h, hz, zero_add]

/-- **Chains of a sheet.**  Let `s` be injective over the map `π₀ ∘ i` of `Y` into the sphere and
let `t` move `s` off itself.  A cycle of the sheet meets the `n`-th translate of a 2-chain of the
sheet as their images in `X` meet for `n = 0`, and not at all otherwise. -/
theorem crossingIndex_translate_sheet (π₀ : C(X, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hπ₀ : IsLocallyInjective π₀) (s : C(Y, E)) (hs : Function.Injective s) (i : C(Y, X))
    (hi : Function.Injective i) (hcomp : π.comp s = π₀.comp i) (t : E ≃ₜ E)
    (ht : ∀ (n : ℤ) y y', (t ^ n) (s y) = s y' → n = 0) {a : singularChain Y 1}
    {σ : singularChain Y 2} (ha : singularChainBoundary Y 1 a = 0)
    (hd : ChainsDisjoint a (singularChainBoundary Y 2 σ)) (n : ℤ) :
    crossingIndex π hπ (singularChainPush 1 s a)
        (singularChainPush 2 ((t ^ n : E ≃ₜ E) : C(E, E)) (singularChainPush 2 s σ)) =
      if n = 0 then crossingIndex π₀ hπ₀ (singularChainPush 1 i a) (singularChainPush 2 i σ)
      else 0 := by
  have ha' : ChainsDisjoint (singularChainBoundary Y 1 a) σ := by
    rw [ha]; exact ChainsDisjoint.zero_left
  have hl : IsLocallyInjective (π₀.comp i) := fun y => by
    obtain ⟨W, hW, hy, hinj⟩ := hπ₀ (i y)
    exact ⟨i ⁻¹' W, hW.preimage i.continuous, hy, fun u hu v hv huv => hi (hinj hu hv huv)⟩
  rw [← singularChainPush_comp]
  split_ifs with hn
  · subst hn
    rw [show ((t ^ (0 : ℤ) : E ≃ₜ E) : C(E, E)).comp s = s from ContinuousMap.ext fun _ => rfl,
      crossingIndex_push π hπ (π₀.comp i) hl s hs hcomp ha' hd,
      crossingIndex_push π₀ hπ₀ (π₀.comp i) hl i hi rfl ha' hd]
  · refine crossingIndex_eq_zero_of_disjoint π hπ (.of_mem
      (singularChainPush_mem_singularChainsIn_of_forall 1 s mem_range_self a)
      (singularChainPush_mem_singularChainsIn_of_forall 2 _ mem_range_self σ)
      (Set.disjoint_left.2 ?_))
    rintro _ ⟨y', rfl⟩ ⟨y, hy⟩
    exact hn (ht n y y' hy)

/-- **A lifted collar.**  The intersection numbers of a cycle of the sheet with the translates of
`σm - t σp - t A`, `A` lying over the part `Z` of `X` that the cycle avoids, are those of the
images of `σm` for `n = 0` and of `σp`, negated, for `n = -1`. -/
theorem crossingIndex_translate_collar (π₀ : C(X, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hπ₀ : Function.Injective π₀) (hπ₀' : IsLocallyInjective π₀) (s : C(Y, E))
    (hs : Function.Injective s) (i : C(Y, X))
    (hi : Function.Injective i) (hcomp : π.comp s = π₀.comp i) (t : E ≃ₜ E)
    (ht : ∀ (n : ℤ) y y', (t ^ n) (s y) = s y' → n = 0)
    (hpt : ∀ (n : ℤ) x, π ((t ^ n) x) = π x) {Z : Set X} {a : singularChain Y 1}
    {σp σm : singularChain Y 2} {A : singularChain E 2}
    (ha : singularChainBoundary Y 1 a = 0) (haZ : a ∈ singularChainsIn Y (i ⁻¹' Zᶜ) 1)
    (hp : singularChainBoundary Y 2 σp ∈ singularChainsIn Y (i ⁻¹' Z) 1)
    (hm : singularChainBoundary Y 2 σm ∈ singularChainsIn Y (i ⁻¹' Z) 1)
    (hA : A ∈ singularChainsIn E (π ⁻¹' (π₀ '' Z)) 2) (n : ℤ) :
    crossingIndex π hπ (singularChainPush 1 s a)
        (singularChainPush 2 ((t ^ n : E ≃ₜ E) : C(E, E))
          (singularChainPush 2 s σm -
            singularChainPush 2 ((t ^ (1 : ℤ) : E ≃ₜ E) : C(E, E))
              (singularChainPush 2 s σp + A))) =
      (if n = 0 then crossingIndex π₀ hπ₀' (singularChainPush 1 i a) (singularChainPush 2 i σm)
        else 0) -
      (if n = -1 then crossingIndex π₀ hπ₀' (singularChainPush 1 i a) (singularChainPush 2 i σp)
        else 0) := by
  have hsi : ∀ y, π (s y) = π₀ (i y) := fun y => ContinuousMap.congr_fun hcomp y
  let tp : ℤ → C(E, E) := fun m => ((t ^ m : E ≃ₜ E) : C(E, E))
  have hd : ∀ {q : ℕ} {c : singularChain E q}, c ∈ singularChainsIn E (π ⁻¹' (π₀ '' Z)) q →
      ChainsDisjoint (singularChainPush 1 s a) c := fun hc =>
    .of_mem (singularChainPush_mem_singularChainsIn 1 s (T := s '' (i ⁻¹' Zᶜ))
        (fun y hy => ⟨y, hy, rfl⟩) haZ) hc
      (disjoint_left.2 fun _ ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩ => hy (by
        rw [← hyx, hsi] at hzx
        exact hπ₀ hzx ▸ hz))
  have hup : ∀ (m : ℤ) {c : singularChain Y 2},
      singularChainBoundary Y 2 c ∈ singularChainsIn Y (i ⁻¹' Z) 1 →
      ChainsDisjoint (singularChainPush 1 s a) (singularChainBoundary E 2
        (singularChainPush 2 (tp m) (singularChainPush 2 s c))) := fun m c hc => by
    rw [singularChainBoundary_singularChainPush, singularChainBoundary_singularChainPush]
    refine hd (singularChainPush_mem_singularChainsIn 1 (tp m) (S := π ⁻¹' (π₀ '' Z))
      (fun x hx => ?_) (singularChainPush_mem_singularChainsIn 1 s (fun y hy => ?_) hc))
    · exact show π ((t ^ m) x) ∈ π₀ '' Z from (hpt m x).symm ▸ hx
    · exact ⟨i y, hy, (hsi y).symm⟩
  have hupA : ∀ m : ℤ, singularChainPush 2 (tp m) A ∈ singularChainsIn E (π ⁻¹' (π₀ '' Z)) 2 :=
    fun m => singularChainPush_mem_singularChainsIn 2 (tp m)
      (fun x hx => show π ((t ^ m) x) ∈ π₀ '' Z from (hpt m x).symm ▸ hx) hA
  have h0 : ∀ d : singularChain E 2,
      ChainsDisjoint (singularChainBoundary E 1 (singularChainPush 1 s a)) d := fun d => by
    rw [singularChainBoundary_singularChainPush, ha, map_zero]; exact ChainsDisjoint.zero_left
  have hd' : ∀ {c : singularChain Y 2}, singularChainBoundary Y 2 c ∈
      singularChainsIn Y (i ⁻¹' Z) 1 → ChainsDisjoint a (singularChainBoundary Y 2 c) :=
    fun hc => .of_mem haZ hc (disjoint_left.2 fun y hy hy' => hy hy')
  have hn1 : (tp n).comp (tp 1) = tp (n + 1) := ContinuousMap.ext fun x => by
    show (t ^ n) ((t ^ (1 : ℤ)) x) = (t ^ (n + 1)) x
    rw [zpow_add]
    rfl
  rw [map_sub, ← singularChainPush_comp 2 (tp n) (tp 1), hn1, map_add]
  show crossingIndex π hπ _ (singularChainPush 2 (tp n) (singularChainPush 2 s σm) -
    (singularChainPush 2 (tp (n + 1)) (singularChainPush 2 s σp) +
      singularChainPush 2 (tp (n + 1)) A)) = _
  have hd2 : ChainsDisjoint (singularChainPush 1 s a) (singularChainBoundary E 2
      (singularChainPush 2 (tp (n + 1)) (singularChainPush 2 s σp) +
        singularChainPush 2 (tp (n + 1)) A)) := by
    rw [map_add]; exact (hup _ hp).add_right (hd (hupA _)).boundary_right
  rw [sub_eq_add_neg, ← neg_one_zsmul, crossingIndex_add_right π hπ (h0 _) (hup n hm) (h0 _)
      (by rw [map_zsmul]; exact hd2.zsmul_right _),
    crossingIndex_zsmul_right π hπ (h0 _) hd2,
    crossingIndex_add_right π hπ (h0 _) (hup _ hp) (h0 _) (hd (hupA _)).boundary_right,
    crossingIndex_eq_zero_of_disjoint π hπ (hd (hupA _)),
    crossingIndex_translate_sheet π hπ π₀ hπ₀' s hs i hi hcomp t ht ha (hd' hm),
    crossingIndex_translate_sheet π hπ π₀ hπ₀' s hs i hi hcomp t ht ha (hd' hp)]
  simp only [add_zero, neg_one_mul, add_eq_zero_iff_eq_neg, ← sub_eq_add_neg]

/-- The intersection number with the chain of a curve does not change along a homotopy off the
boundary of the 2-chain. -/
theorem crossingIndex_eq_of_homotopic {S : Set E} (G : C(unitInterval × Circle, E))
    (c₀ c₁ : C(Circle, E)) (h₀ : ∀ z, G (0, z) = c₀ z) (h₁ : ∀ z, G (1, z) = c₁ z)
    (hG : ∀ x, G x ∉ S) {τ : singularChain E 2}
    (hτ : singularChainBoundary E 2 τ ∈ singularChainsIn E S 1) :
    crossingIndex π hπ (loopChain c₁) τ = crossingIndex π hπ (loopChain c₀) τ :=
  crossingIndex_eq_of_homologous π hπ (singularChainBoundary_loopChain _)
    (singularChainBoundary_annulusChain G c₀ c₁ h₀ h₁)
    (.of_mem (singularChainsIn_mono (S := range G) (T := Sᶜ) (range_subset_iff.2 hG) 2
      (annulusChain_mem_range G)) hτ disjoint_compl_left)
    (.of_mem (singularChainsIn_mono (S := range c₀) (T := Sᶜ)
      (range_subset_iff.2 fun z => h₀ z ▸ hG (0, z)) 1 (loopChain_mem_range c₀)) hτ disjoint_compl_left)


section NormedSpace

variable {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Y]
  (π : C(V, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hπ : IsLocallyInjective π)

/-- The intersection number of a cycle of a normed space with a 2-chain that has the boundary of
`w + τ - ∑ col m • ρ m`, when `w` misses the cycle. -/
theorem crossingIndex_eq_sub_sum {ι : Type*} [Fintype ι] {Z : Set V} {α : singularChain V 1}
    (hα0 : singularChainBoundary V 1 α = 0)
    (hα : α ∈ singularChainsIn V Zᶜ 1) {w τ σ : singularChain V 2}
    (hw : w ∈ singularChainsIn V Z 2)
    (hτ : singularChainBoundary V 2 τ ∈ singularChainsIn V Z 1) (ρ : ι → singularChain V 2)
    (hρ : ∀ m, singularChainBoundary V 2 (ρ m) ∈ singularChainsIn V Z 1) (col : ι → ℤ)
    (hσ : singularChainBoundary V 2 σ = singularChainBoundary V 2 w +
      singularChainBoundary V 2 τ - ∑ m, col m • singularChainBoundary V 2 (ρ m)) :
    crossingIndex π hπ α σ =
      crossingIndex π hπ α τ - ∑ m, col m * crossingIndex π hπ α (ρ m) := by
  have hd : ∀ {q : ℕ} {c : singularChain V q}, c ∈ singularChainsIn V Z q → ChainsDisjoint α c :=
    fun hc => .of_mem hα hc disjoint_compl_left
  have h0 : ∀ d : singularChain V 2, ChainsDisjoint (singularChainBoundary V 1 α) d := fun d => by
    rw [hα0]; exact ChainsDisjoint.zero_left
  have hw' := singularChainBoundary_mem_singularChainsIn hw
  have hsum : singularChainBoundary V 2 (∑ m, -col m • ρ m) ∈ singularChainsIn V Z 1 := by
    rw [map_sum]
    exact Submodule.sum_mem _ fun m _ => by rw [map_zsmul]; exact Submodule.smul_mem _ _ (hρ m)
  have hwτ : singularChainBoundary V 2 (w + τ) ∈ singularChainsIn V Z 1 := by
    rw [map_add]; exact Submodule.add_mem _ hw' hτ
  have heq : singularChainBoundary V 2 σ =
      singularChainBoundary V 2 (w + τ + ∑ m, -col m • ρ m) := by
    simp only [hσ, map_add, map_neg, map_sum, map_zsmul, neg_smul, Finset.sum_neg_distrib,
      sub_eq_add_neg]
  rw [crossingIndex_eq_of_boundary_eq π hπ hα0 heq
      (hd (by rw [map_add]; exact Submodule.add_mem _ hwτ hsum)),
    crossingIndex_add_right π hπ (h0 _) (hd hwτ) (h0 _) (hd hsum),
    crossingIndex_add_right π hπ (h0 _) (hd hw') (h0 _) (hd hτ),
    crossingIndex_eq_zero_of_disjoint π hπ (hd hw), zero_add,
    crossingIndex_sum_right π hπ _ _ hα0
      fun m _ => hd (by rw [map_zsmul]; exact Submodule.smul_mem _ _ (hρ m))]
  simp only [crossingIndex_zsmul_right π hπ (h0 _) (hd (hρ _)), neg_mul, Finset.sum_neg_distrib,
    ← sub_eq_add_neg]

/-- The intersection number of a curve with a chain of `Y` that has the boundary
`cc - ∑ col m • e m`, when in a part `N` missed by the curve `cc` differs from `ca` by a
boundary. -/
theorem crossingIndex_pushOff_eq {ι : Type*} [Fintype ι]
    (i : C(Y, V)) (γ : C(Circle, V)) {N : Set V} (e : ι → C(Circle, Y))
    (hγN : ∀ z, γ z ∉ N) (hγe : ∀ m z z', γ z ≠ i (e m z')) (cc : C(Circle, Y))
    (cN ca : C(Circle, N)) (hcN : ∀ z, (cN z : V) = i (cc z))
    {w : singularChain N 2} (hw : singularChainBoundary N 2 w = loopChain cN - loopChain ca)
    {σ : singularChain Y 2} (col : ι → ℤ)
    (hσ : singularChainBoundary Y 2 σ = loopChain cc - ∑ m, col m • loopChain (e m))
    {τ : singularChain V 2} (a : C(Circle, V)) (ha : ∀ z, (ca z : V) = a z)
    (hτ : singularChainBoundary V 2 τ = loopChain a) (ρ : ι → singularChain V 2)
    (hρ : ∀ m, singularChainBoundary V 2 (ρ m) = loopChain (i.comp (e m))) :
    crossingIndex π hπ (loopChain γ) (singularChainPush 2 i σ) =
      crossingIndex π hπ (loopChain γ) τ - ∑ m, col m * crossingIndex π hπ (loopChain γ) (ρ m) := by
  let vN : C(N, V) := ⟨Subtype.val, continuous_subtype_val⟩
  let Z : Set V := (range γ)ᶜ
  have hZ : ∀ {c : C(Circle, V)}, (∀ z z', γ z ≠ c z') → loopChain c ∈ singularChainsIn V Z 1 :=
    fun {c} hc => singularChainsIn_mono (S := range c) (T := Z)
      (range_subset_iff.2 fun z' ⟨z, hz⟩ => hc z z' hz) 1 (loopChain_mem_range c)
  refine crossingIndex_eq_sub_sum π hπ (Z := Z) (singularChainBoundary_loopChain γ) ?_ (w := singularChainPush 2 vN w) ?_ ?_ ρ ?_
    col ?_
  · rw [compl_compl]; exact loopChain_mem_range γ
  · exact singularChainPush_mem_singularChainsIn_of_forall 2 vN
      (T := Z) (fun x hx => by
        obtain ⟨z, hz⟩ := hx
        exact hγN z ((show γ z = (x : V) from hz) ▸ x.2)) w
  · rw [hτ]; exact hZ fun z z' hzz' => hγN z (by rw [hzz', ← ha]; exact (ca z').2)
  · exact fun m => by rw [hρ]; exact hZ fun z z' => hγe m z z'
  · have hb : ∀ {X : Type} [TopologicalSpace X] (f : C(X, V)) (d : singularChain X 2),
        singularChainBoundary V 2 (singularChainPush 2 f d) =
          singularChainPush 1 f (singularChainBoundary X 2 d) :=
      fun f d => singularChainBoundary_singularChainPush 2 f d
    simp only [hb, hσ, hw, map_sub, map_sum, map_zsmul, singularChainPush_loopChain, hτ, hρ]
    rw [show vN.comp cN = i.comp cc from ContinuousMap.ext hcN,
      show vN.comp ca = a from ContinuousMap.ext ha, sub_add_cancel]

end NormedSpace

end Knot
