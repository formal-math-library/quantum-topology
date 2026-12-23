/-
The external sum of two orbibundles.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Topology

/-!
# The external sum

Over the product of two orbifolds the pairs of vectors of two orbibundles form an orbibundle.

## Main definitions

* `GromovWitten.Orbibundle.prod`: the external sum.
-/

open Set Topology StableMappingClass.Moduli

universe u

noncomputable section

namespace GromovWitten

variable {D D' v v' : ℕ} {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B']

/-- Two actions together. -/
def prodRep {G G' : Type} [Group G] [Group G'] (ρ : G →* ((Fin v → ℂ) ≃L[ℂ] (Fin v → ℂ)))
    (ρ' : G' →* ((Fin v' → ℂ) ≃L[ℂ] (Fin v' → ℂ))) :
    G × G' →* ((Fin (v + v') → ℂ) ≃L[ℂ] (Fin (v + v') → ℂ)) where
  toFun γ := ((splitCoord v v').trans ((ρ γ.1).prodCongr (ρ' γ.2))).trans (splitCoord v v').symm
  map_one' := ContinuousLinearEquiv.ext (funext fun y => by
    simp only [Prod.fst_one, Prod.snd_one, map_one]
    exact (splitCoord v v').symm_apply_apply y)
  map_mul' γ γ' := ContinuousLinearEquiv.ext (funext fun y => by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    exact congrArg (splitCoord v v').symm (congrArg (Prod.map (ρ γ.1) (ρ' γ.2))
      ((splitCoord v v').apply_symm_apply (ρ γ'.1 (splitCoord v v' y).1,
        ρ' γ'.2 (splitCoord v v' y).2)).symm))

/-- The coordinates of a point and a pair of vectors, as two points with a vector each. -/
def splitPair : ((Fin (D + D') → ℂ) × (Fin (v + v') → ℂ)) ≃ₜ
    ((Fin D → ℂ) × (Fin v → ℂ)) × ((Fin D' → ℂ) × (Fin v' → ℂ)) :=
  ((splitCoord D D').toHomeomorph.prodCongr (splitCoord v v').toHomeomorph).trans
    (Homeomorph.prodProdProdComm _ _ _ _)

/-- Products of maps that are open on open sets are open there. -/
theorem isOpen_image_prodMap {X X' Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y'] {f : X → Y} {f' : X' → Y'} {S : Set X} {S' : Set X'}
    (hS : IsOpen S) (hS' : IsOpen S') (h : ∀ O ⊆ S, IsOpen O → IsOpen (f '' O))
    (h' : ∀ O ⊆ S', IsOpen O → IsOpen (f' '' O)) {O : Set (X × X')} (hO : O ⊆ S ×ˢ S')
    (hOo : IsOpen O) : IsOpen (Prod.map f f' '' O) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨⟨x, x'⟩, hx, rfl⟩
  obtain ⟨A, A', hA, hA', hxA, hxA', hAO⟩ := isOpen_prod_iff.1 hOo x x' hx
  refine ⟨(f '' (A ∩ S)) ×ˢ (f' '' (A' ∩ S')), ?_, (h _ inter_subset_right (hA.inter hS)).prod
    (h' _ inter_subset_right (hA'.inter hS')), ⟨x, ⟨hxA, (hO hx).1⟩, rfl⟩,
    ⟨x', ⟨hxA', (hO hx).2⟩, rfl⟩⟩
  rintro ⟨_, _⟩ ⟨⟨y, hy, rfl⟩, y', hy', rfl⟩
  exact ⟨(y, y'), hAO ⟨hy.1, hy'.1⟩, rfl⟩

variable {V V' : Type u} [TopologicalSpace V] [TopologicalSpace V'] {proj : V → B} {proj' : V' → B'}
  {c : OrbifoldChart D B} {c' : OrbifoldChart D' B'}

/-- The product of two charts. -/
def OrbibundleChart.prod (e : OrbibundleChart proj c v) (e' : OrbibundleChart proj' c' v') :
    OrbibundleChart (Prod.map proj proj') (c.prod c') (v + v') where
  source := splitCoord D D' ⁻¹' (e.source ×ˢ e'.source)
  isOpen_source := (e.isOpen_source.prod e'.isOpen_source).preimage (splitCoord D D').continuous
  convex_source := (e.convex_source.prod e'.convex_source).linear_preimage
    ((splitCoord D D').toLinearEquiv.toLinearMap.restrictScalars ℝ)
  zero_mem := by simp [e.zero_mem, e'.zero_mem]
  source_subset u hu := ⟨e.source_subset hu.1, e'.source_subset hu.2⟩
  act_mem γ u hu := mem_of_eq_of_mem (s := e.source ×ˢ e'.source)
    ((splitCoord D D').apply_symm_apply (c.act γ.1 (splitCoord D D' u).1,
      c'.act γ.2 (splitCoord D D' u).2)) ⟨e.act_mem γ.1 _ hu.1, e'.act_mem γ.2 _ hu.2⟩
  rep := prodRep e.rep e'.rep
  toFun q := Prod.map e.toFun e'.toFun (splitPair q)
  continuousOn := (e.continuousOn.prodMap e'.continuousOn).comp splitPair.continuous.continuousOn
    fun q hq => ⟨⟨hq.1.1, trivial⟩, hq.1.2, trivial⟩
  isOpen_image O hO hOo := by
    have h := isOpen_image_prodMap (e.isOpen_source.prod isOpen_univ)
      (e'.isOpen_source.prod isOpen_univ) e.isOpen_image e'.isOpen_image (O := splitPair '' O)
      (by
        rintro _ ⟨q, hq, rfl⟩
        exact ⟨⟨(hO hq).1.1, trivial⟩, (hO hq).1.2, trivial⟩) (splitPair.isOpenMap _ hOo)
    rwa [image_image] at h
  eq_iff u hu u' hu' y y' := by
    refine Prod.ext_iff.trans ((and_congr (e.eq_iff _ hu.1 _ hu'.1 (splitCoord v v' y).1
      (splitCoord v v' y').1) (e'.eq_iff _ hu.2 _ hu'.2 (splitCoord v v' y).2
        (splitCoord v v' y').2)).trans ?_)
    constructor
    · rintro ⟨⟨γ, h₁, h₂⟩, γ', h₃, h₄⟩
      exact ⟨(γ, γ'), (ContinuousLinearEquiv.symm_apply_eq _).2 (Prod.ext h₁ h₃),
        (ContinuousLinearEquiv.symm_apply_eq _).2 (Prod.ext h₂ h₄)⟩
    · rintro ⟨γ, h₁, h₂⟩
      have h₁' := (ContinuousLinearEquiv.symm_apply_eq (splitCoord D D')).1 h₁
      have h₂' := (ContinuousLinearEquiv.symm_apply_eq (splitCoord v v')).1 h₂
      exact ⟨⟨γ.1, congrArg Prod.fst h₁', congrArg Prod.fst h₂'⟩, γ.2, congrArg Prod.snd h₁',
        congrArg Prod.snd h₂'⟩
  proj_apply u hu y := Prod.ext (e.proj_apply _ hu.1 _) (e'.proj_apply _ hu.2 _)

namespace Orbibundle

variable {chart : B → OrbifoldChart D B} {chart' : B' → OrbifoldChart D' B'} {w : Fin v → ℕ}
  {w' : Fin v' → ℕ}

/-- The action with the weights of both on a pair of vectors. -/
theorem splitCoord_weightScale (t : ℂ) (y : Fin (v + v') → ℂ) :
    splitCoord v v' (weightScale (Fin.append w w') t y) =
      (weightScale w t (splitCoord v v' y).1, weightScale w' t (splitCoord v v' y).2) :=
  Prod.ext (funext fun i => congrArg (t ^ · * _) (Fin.append_left w w' i))
    (funext fun i => congrArg (t ^ · * _) (Fin.append_right w w' i))

/-- **The external sum** of two orbibundles. -/
def prod (E : Orbibundle chart w) (E' : Orbibundle chart' w') :
    Orbibundle (fun z : B × B' => (chart z.1).prod (chart' z.2)) (Fin.append w w') where
  Total := E.Total × E'.Total
  proj := E.proj.prodMap E'.proj
  zero := E.zero.prodMap E'.zero
  scale t := Prod.map (E.scale t) (E'.scale t)
  chartAt z := (E.chartAt z.1).prod (E'.chartAt z.2)
  apply_zero z := Prod.ext (by simpa [OrbifoldChart.prod] using E.apply_zero z.1)
    (by simpa [OrbifoldChart.prod] using E'.apply_zero z.2)
  exists_eq x := by
    obtain ⟨y, hy⟩ := E.exists_eq x.1
    obtain ⟨y', hy'⟩ := E'.exists_eq x.2
    have h0 := map_zero (splitCoord D D')
    have h := (splitCoord v v').apply_symm_apply (y, y')
    exact ⟨(splitCoord v v').symm (y, y'), Prod.ext
      ((congrArg₂ (fun u a => (E.chartAt (E.proj x.1)).toFun (u, a)) (congrArg Prod.fst h0)
        (congrArg Prod.fst h)).trans hy)
      ((congrArg₂ (fun u a => (E'.chartAt (E'.proj x.2)).toFun (u, a)) (congrArg Prod.snd h0)
        (congrArg Prod.snd h)).trans hy')⟩
  zero_apply z u hu := Prod.ext (E.zero_apply z.1 _ hu.1) (E'.zero_apply z.2 _ hu.2)
  scale_apply z u hu t y := Prod.ext
    ((E.scale_apply z.1 _ hu.1 t _).trans (congrArg (fun a => (E.chartAt z.1).toFun (_, a))
      (congrArg Prod.fst (splitCoord_weightScale t y)).symm))
    ((E'.scale_apply z.2 _ hu.2 t _).trans (congrArg (fun a => (E'.chartAt z.2).toFun (_, a))
      (congrArg Prod.snd (splitCoord_weightScale t y)).symm))
  exists_linear z z' u hu u' hu' h := by
    obtain ⟨A, hA⟩ := E.exists_linear z.1 z'.1 _ hu.1 _ hu'.1 (congrArg Prod.fst h)
    obtain ⟨A', hA'⟩ := E'.exists_linear z.2 z'.2 _ hu.2 _ hu'.2 (congrArg Prod.snd h)
    refine ⟨((splitCoord v v').trans (A.prodCongr A')).trans (splitCoord v v').symm, fun y => ?_⟩
    have h1 := (splitCoord v v').apply_symm_apply (A (splitCoord v v' y).1,
      A' (splitCoord v v' y).2)
    exact Prod.ext ((hA _).trans (congrArg (fun a => (E.chartAt z'.1).toFun (_, a))
      (congrArg Prod.fst h1).symm)) ((hA' _).trans
        (congrArg (fun a => (E'.chartAt z'.2).toFun (_, a)) (congrArg Prod.snd h1).symm))
  weight_pos i := by
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact E.weight_pos i
    | right i => rw [Fin.append_right]; exact E'.weight_pos i

end Orbibundle

end GromovWitten
