/-
Labels of pairs of handlebodies under diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BasedGroupoid
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ClassSquares
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DiffeoLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Labels

/-!
# Labels under diffeomorphisms

A based diffeomorphism carries the label of a pair of handlebodies to that of the image. This is
compatible with surgery on a circle.

## Main definitions

* `FurtherProofs.FloerNaturality.BasedSurface.Diffeo.label`: the image of a label.

## Main results

* `FurtherProofs.FloerNaturality.BasedSurface.Diffeo.label_chernLabel`: labels of images;
* `FurtherProofs.FloerNaturality.BasedSurface.Diffeo.label_of_isTrivial`: isotopies;
* `FurtherProofs.FloerNaturality.Cut.Induces.label_eq`: labels after surgery.
-/

noncomputable section

open Set Canon Bruschlinsky
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

namespace BasedSurface.Diffeo

variable {F F' F'' : BasedSurface}

/-- The windings along the image of a loop. -/
theorem winding_loops (g : Diffeo F F') (x : FundamentalGroup F F.point) :
    F'.winding (g.loops x) = F.winding x ∘ₗ g.pullback := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap p
  let p' : Path F'.point F'.point :=
    (p.map g.toDiffeomorph.continuous).cast g.map_point.symm g.map_point.symm
  have h1 : g.loops (.mk p) = FundamentalGroup.fromPath (.mk p') := g.loops_eq fun t => rfl
  have h2 : F'.winding (FundamentalGroup.fromPath (.mk p')) =
      degree ((⟨g, g.toDiffeomorph.continuous⟩ : C(F, F')).comp ℓ) :=
    winding_eq_degree fun t => congrArg g (hℓ t)
  rw [h1, h2, show F.winding (.mk p) = degree ℓ from winding_eq_degree hℓ]
  exact LinearMap.ext fun κ => (degree_pullback _ _ _).symm

/-- One diffeomorphism after another on classes. -/
theorem pullback_trans (g : Diffeo F F') (g' : Diffeo F' F'') :
    (g.trans g').pullback = g.pullback ∘ₗ g'.pullback :=
  LinearMap.ext fun κ => Bruschlinsky.pullback_comp (⟨g, g.toDiffeomorph.continuous⟩ : C(F, F'))
    ⟨g', g'.toDiffeomorph.continuous⟩ κ

/-- Diffeomorphisms that are isotopic to the identity do nothing on classes. -/
theorem pullback_of_isTrivial {g : Diffeo F F} (hg : g.IsTrivial) : g.pullback = LinearMap.id := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : PathConnectedSpace F := .of_locallyPathConnectedSpace
  refine LinearMap.ext fun κ => sub_eq_zero.1 (eq_zero_of_loopPairing_eq_zero F.point _
    (DFunLike.congr_fun (addMonoidHom_ext_of (g := 0) fun x => ?_)))
  have h := DFunLike.congr_fun (g.winding_loops x) κ
  rw [loops_of_isTrivial hg] at h
  exact (map_sub (F.winding x) _ _).trans (sub_eq_zero.2 h.symm)

/-- The image of the label of a pair of handlebodies. -/
def label (g : Diffeo F F') (Λ : Set ((H1 F →ₗ[ℤ] ℤ) × ℤ)) : Set ((H1 F' →ₗ[ℤ] ℤ) × ℤ) :=
  (fun z => (z.1 ∘ₗ g.pullback, z.2)) '' Λ

variable {Λ : Set ((H1 F →ₗ[ℤ] ℤ) × ℤ)}

/-- Labels under one diffeomorphism after another. -/
theorem label_trans (g : Diffeo F F') (g' : Diffeo F' F'') :
    (g.trans g').label Λ = g'.label (g.label Λ) := by
  rw [label, label, label, image_image]
  exact image_congr fun z _ => by rw [pullback_trans, LinearMap.comp_assoc]

/-- Diffeomorphisms that are isotopic to the identity do nothing on labels. -/
theorem label_of_isTrivial {g : Diffeo F F} (hg : g.IsTrivial) : g.label Λ = Λ := by
  rw [label, pullback_of_isTrivial hg]
  exact image_id' Λ

/-- Labels under a diffeomorphism and its inverse. -/
theorem label_symm_label (g : Diffeo F F') : g.symm.label (g.label Λ) = Λ := by
  rw [← label_trans]
  exact label_of_isTrivial (isTrivial_of_apply_eq _ g.toDiffeomorph.symm_apply_apply)

/-- Labels under the inverse of a diffeomorphism and the diffeomorphism. -/
theorem label_label_symm (g : Diffeo F F') {Λ : Set ((H1 F' →ₗ[ℤ] ℤ) × ℤ)} :
    g.label (g.symm.label Λ) = Λ := by
  rw [← label_trans]
  exact label_of_isTrivial (isTrivial_of_apply_eq _ g.toDiffeomorph.apply_symm_apply)

/-- Diffeomorphisms are surjective on classes. -/
theorem pullback_surjective (g : Diffeo F F') : Function.Surjective g.pullback := fun κ =>
  ⟨g.symm.pullback κ, (DFunLike.congr_fun (g.pullback_trans g.symm) κ).symm.trans (by
    rw [self_trans_symm, pullback_of_isTrivial (isTrivial_of_apply_eq _ fun _ => rfl),
      LinearMap.id_apply])⟩

/-- **The label of the image of a pair of handlebodies.** -/
theorem label_chernLabel (g : Diffeo F F') (V X : Body F) (κ : H1 F') :
    g.label (chernLabel V X (g.pullback κ)) = chernLabel (V.map g.loops) (X.map g.loops) κ := by
  have h1 : ∀ {V : Body F} {L : H1 F →ₗ[ℤ] ℤ}, L ∈ V.windings →
      L ∘ₗ g.pullback ∈ Body.windings (V.map g.loops) := fun h => by
    obtain ⟨x, hx, rfl⟩ := Body.mem_windings.1 h
    exact Body.mem_windings.2 ⟨_, Subgroup.mem_map_of_mem _ hx, g.winding_loops x⟩
  have h2 : ∀ {V : Body F} {L : H1 F' →ₗ[ℤ] ℤ}, L ∈ Body.windings (V.map g.loops) →
      ∃ L₀ ∈ V.windings, L₀ ∘ₗ g.pullback = L := fun h => by
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := Body.mem_windings.1 h
    exact ⟨_, Body.mem_windings.2 ⟨x, hx, rfl⟩, (g.winding_loops x).symm⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨L, k⟩, ⟨⟨hV, hX⟩, hk⟩, rfl⟩
    exact ⟨⟨h1 hV, h1 hX⟩, hk⟩
  · rintro ⟨L, k⟩ ⟨⟨hV, hX⟩, hk⟩
    obtain ⟨L₀, h₀, rfl⟩ := h2 hV
    obtain ⟨L₁, h₁, h⟩ := h2 hX
    obtain rfl := LinearMap.ext fun κ => by
      obtain ⟨κ', rfl⟩ := g.pullback_surjective κ
      exact DFunLike.congr_fun h κ'
    exact ⟨(L₁, k), ⟨⟨h₀, h₁⟩, hk⟩, rfl⟩

end BasedSurface.Diffeo

namespace Cut

open BasedSurface

variable {F F' : BasedSurface} {K : Cut F} {K' : Cut F'} {g : Diffeo F F'}
  {h : Diffeo K.base K'.base} {A : Set F}

/-- Windings before and after surgery under diffeomorphisms. -/
theorem Induces.isWinding (hK : K.Induces K' g h) (hA : K.curve.range ⊆ A)
    {L₀ : H1 K.base →ₗ[ℤ] ℤ} {L : H1 F →ₗ[ℤ] ℤ} (hL : K.IsWinding A L₀ L) :
    K'.IsWinding (g '' A) (L₀ ∘ₗ h.pullback) (L ∘ₗ g.pullback) := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := hL
  let p' : Path F'.point F'.point :=
    (p.map g.toDiffeomorph.continuous).cast g.map_point.symm g.map_point.symm
  let q' : Path K'.base.point K'.base.point :=
    (q.map h.toDiffeomorph.continuous).cast h.map_point.symm h.map_point.symm
  refine ⟨p', q', ?_, fun t => ?_, ?_, ?_⟩
  · rintro t ⟨x, hx, hxt⟩
    exact hp t (g.toDiffeomorph.injective hxt ▸ hx)
  · exact (congrArg h (hq t)).trans (hK.apply_toFun _ fun ht => hp t (hA ht))
  · rw [← h.winding_loops, h.loops_eq (p' := q') fun t => rfl]
  · rw [← g.winding_loops, g.loops_eq (p' := p') fun t => rfl]

/-- **Labels after surgery under diffeomorphisms.** -/
theorem Induces.label_eq (hK : K.Induces K' g h) (hA : K.curve.range ⊆ A)
    (Λ : Set ((H1 K.base →ₗ[ℤ] ℤ) × ℤ)) :
    g.label (K.label A Λ) = K'.label (g '' A) (h.label Λ) := by
  have h1 : ∀ {F F' : BasedSurface} {K : Cut F} {K' : Cut F'} {g : Diffeo F F'}
      {h : Diffeo K.base K'.base} {A : Set F} (_ : K.Induces K' g h) (_ : K.curve.range ⊆ A)
      (Λ : Set ((H1 K.base →ₗ[ℤ] ℤ) × ℤ)),
      g.label (K.label A Λ) ⊆ K'.label (g '' A) (h.label Λ) := by
    rintro F F' K K' g h A hK hA Λ _ ⟨⟨L, k⟩, ⟨L₀, h₀, hL⟩, rfl⟩
    exact ⟨_, ⟨_, h₀, rfl⟩, hK.isWinding hA hL⟩
  refine (h1 hK hA Λ).antisymm ?_
  have hgA : g.symm '' (g '' A) = A := by
    rw [image_image]
    exact (image_congr fun x _ => g.toDiffeomorph.symm_apply_apply x).trans (image_id' A)
  have h2 := h1 hK.symm (A := g '' A) (hK.image_curve ▸ image_mono hA) (h.label Λ)
  rw [h.label_symm_label, hgA] at h2
  rw [← g.label_label_symm (Λ := K'.label _ _)]
  exact image_mono h2

end Cut

end FurtherProofs.FloerNaturality

end
