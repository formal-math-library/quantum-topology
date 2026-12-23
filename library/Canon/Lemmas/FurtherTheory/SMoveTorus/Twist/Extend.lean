/-
Maps supported in an embedded plane region; paths of homeomorphisms which fix the discs.
-/
import Canon.Bordism.ParametrizedSurface
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Mathlib.Topology.Piecewise

/-!
# Maps supported in an embedded region

A continuous family of maps of a compact set of the plane, fixed on its frontier, extends by the
identity through an injective map of the set into a space, continuously in the parameter.  A path
of homeomorphisms which fix the discs of an extended surface is an isotopy as soon as its start
preserves orientation.

## Main results

* `BordismPresentation.ModularFunctor.exists_extension`, `bijective_extension`.
* `BordismPresentation.ModularFunctor.isotopic_of_path`.
* `BordismPresentation.ModularFunctor.morphism_eq_of_isotopic`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface Set Metric Function

noncomputable section

namespace BordismPresentation.ModularFunctor

section Extension

variable {P M : Type*} [TopologicalSpace P] [TopologicalSpace M] [T2Space M] {K W : Set ℂ}
  {φ : ℂ → M} {g : P → ℂ → ℂ}

/-- **Extension by the identity.** A family of maps of a compact set, fixed off an open part of it
whose image is open, extends by the identity. -/
theorem exists_extension (hK : IsCompact K) (hWK : W ⊆ K) (hφ : ContinuousOn φ K) (hi : InjOn φ K)
    (hopen : IsOpen (φ '' W)) (hg : ContinuousOn (uncurry g) (univ ×ˢ K))
    (hgK : ∀ p, MapsTo (g p) K K) (hid : ∀ p, ∀ z ∈ K \ W, g p z = z) :
    ∃ H : C(P × M, M), (∀ p, ∀ z ∈ K, H (p, φ z) = φ (g p z)) ∧
      ∀ p, ∀ x ∉ φ '' W, H (p, x) = x := by
  classical
  have hnon : Nonempty ℂ := ⟨0⟩
  set F : P × M → M := fun q =>
    if q.2 ∈ φ '' K then φ (g q.1 (invFunOn φ K q.2)) else q.2 with hF
  have hon : ∀ p, ∀ z ∈ K, F (p, φ z) = φ (g p z) := fun p z hz => by
    simp only [hF, if_pos (mem_image_of_mem φ hz), hi.leftInvOn_invFunOn hz]
  have hoff : ∀ p, ∀ x ∉ φ '' W, F (p, x) = x := fun p x hx => by
    by_cases hxK : x ∈ φ '' K
    · obtain ⟨z, hz, rfl⟩ := hxK
      rw [hon p z hz, hid p z ⟨hz, fun h => hx (mem_image_of_mem φ h)⟩]
    · exact if_neg hxK
  have h₁ : IsClosed ((univ : Set P) ×ˢ (φ '' K)) :=
    isClosed_univ.prod (hK.image_of_continuousOn hφ).isClosed
  have h₂ : IsClosed ((univ : Set P) ×ˢ (φ '' W)ᶜ) := isClosed_univ.prod hopen.isClosed_compl
  have hcov : (univ : Set P) ×ˢ (φ '' K) ∪ univ ×ˢ (φ '' W)ᶜ = univ := by
    refine eq_univ_of_forall fun q => ?_
    by_cases h : q.2 ∈ φ '' W
    · exact .inl ⟨trivial, image_mono hWK h⟩
    · exact .inr ⟨trivial, h⟩
  have hc : Continuous F := by
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_snd.congr fun q hq => hoff q.1 q.2 hq.2)
      h₁ h₂
    have h3 : ContinuousOn (fun q : P × M => φ (g q.1 (invFunOn φ K q.2))) (univ ×ˢ (φ '' K)) :=
      hφ.comp (hg.comp (continuousOn_fst.prodMk ((Jordan.continuousOn_invFunOn hK hφ hi).comp
        continuousOn_snd fun q hq => hq.2)) fun q hq => ⟨trivial, invFunOn_mem hq.2⟩)
        fun q hq => hgK _ (invFunOn_mem hq.2)
    exact h3.congr fun q hq => if_pos hq.2
  exact ⟨⟨F, hc⟩, hon, hoff⟩

omit [TopologicalSpace P] [TopologicalSpace M] [T2Space M] in
/-- The extension of a bijection is bijective. -/
theorem bijective_extension (hi : InjOn φ K) (hWK : W ⊆ K) {p : P} (hb : BijOn (g p) K K)
    {H : P × M → M} (hon : ∀ z ∈ K, H (p, φ z) = φ (g p z))
    (hoff : ∀ x ∉ φ '' W, H (p, x) = x) : Bijective fun x => H (p, x) := by
  have hout : ∀ x ∉ φ '' K, H (p, x) = x := fun x hx => hoff x fun h => hx (image_mono hWK h)
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · dsimp only at hxy
    by_cases hx : x ∈ φ '' K <;> by_cases hy : y ∈ φ '' K
    · obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb', rfl⟩ := hy
      rw [hon a ha, hon b hb'] at hxy
      rw [hb.injOn ha hb' (hi (hb.mapsTo ha) (hb.mapsTo hb') hxy)]
    · obtain ⟨a, ha, rfl⟩ := hx
      rw [hon a ha, hout y hy] at hxy
      exact absurd (hxy ▸ mem_image_of_mem φ (hb.mapsTo ha)) hy
    · obtain ⟨b, hb', rfl⟩ := hy
      rw [hout x hx, hon b hb'] at hxy
      exact absurd (hxy ▸ mem_image_of_mem φ (hb.mapsTo hb')) hx
    · rwa [hout x hx, hout y hy] at hxy
  · by_cases hy : y ∈ φ '' K
    · obtain ⟨b, hb', rfl⟩ := hy
      obtain ⟨a, ha, rfl⟩ := hb.surjOn hb'
      exact ⟨φ a, hon a ha⟩
    · exact ⟨y, hout y hy⟩

end Extension

variable {S T : ParametrizedSurface}

/-- A homeomorphism which is the identity off the interior fixes the discs. -/
theorem apply_disc_of_fixed {h : T.surface.carrier → T.surface.carrier}
    (hfix : ∀ x ∉ T.openBody, h x = x) (i : T.index) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    h (T.disc i z) = T.disc i z :=
  hfix _ fun h => h (mem_iUnion.2 ⟨i, z, hz, rfl⟩)

/-- **A path of homeomorphisms fixing the discs is an isotopy.** -/
theorem isotopic_of_path {a b : T.surface.carrier ≃ₜ T.surface.carrier}
    (ha : IsDiscHomeo (_root_.Equiv.refl T.index) a)
    (H : C(unitInterval × T.surface.carrier, T.surface.carrier))
    (hbij : ∀ t, Bijective fun x => H (t, x)) (h0 : ∀ x, H (0, x) = a x)
    (h1 : ∀ x, H (1, x) = b x) (hfix : ∀ t, ∀ x ∉ T.openBody, H (t, x) = x) :
    ∃ hb : IsDiscHomeo (_root_.Equiv.refl T.index) b, Isotopic ⟨a, ha⟩ ⟨b, hb⟩ := by
  let k : unitInterval → T.surface.carrier ≃ₜ T.surface.carrier := fun t =>
    Continuous.homeoOfEquivCompactToT2 (f := _root_.Equiv.ofBijective _ (hbij t))
      (H.continuous.comp (continuous_const.prodMk continuous_id))
  have hF : Continuous fun p : unitInterval × T.surface.carrier => a.symm.trans (k p.1) p.2 :=
    H.continuous.comp (continuous_fst.prodMk (a.symm.continuous.comp continuous_snd))
  have hF0 : a.symm.trans (k 0) = 1 := Homeomorph.ext fun y => (h0 _).trans (a.apply_symm_apply y)
  have hk : ∀ t, IsDiscHomeo (_root_.Equiv.refl T.index) (k t) := fun t => by
    refine ⟨?_, fun i z hz => apply_disc_of_fixed (hfix t) i hz⟩
    have e : a.trans (a.symm.trans (k t)) = k t := Homeomorph.ext fun x =>
      congrArg (k t) (a.symm_apply_apply x)
    exact e ▸ ha.1.trans_of_isInteriorPoint (Surface.homeomorphPreserves_of_isotopy
      (o := T.surface.orientation) (F := fun t => a.symm.trans (k t)) hF hF0
      (fun _ _ _ => BoundarylessManifold.isInteriorPoint) t)
      fun _ _ => BoundarylessManifold.isInteriorPoint
  have e1 : k 1 = b := Homeomorph.ext h1
  exact ⟨e1 ▸ hk 1, H, h0, h1, fun t => ⟨⟨k t, hk t⟩, fun x => rfl⟩⟩

/-- A morphism represented by a homeomorphism fixing the discs keeps every circle. -/
theorem perm_eq_refl {f : Morphism T T} {h : T.surface.carrier ≃ₜ T.surface.carrier}
    (hf : f.IsRepresentedBy h) (hh : IsDiscHomeo (_root_.Equiv.refl T.index) h) :
    f.perm = _root_.Equiv.refl T.index := by
  obtain ⟨hh', -⟩ := hf
  refine _root_.Equiv.ext fun i => by_contra fun hne => ?_
  have e : T.disc (f.perm i) 0 = T.disc i 0 := by
    rw [← hh'.2 i 0 (mem_closedBall_self zero_le_one), hh.2 i 0 (mem_closedBall_self zero_le_one)]
    rfl
  exact disjoint_left.1 (T.disjoint_disc hne) (mem_image_of_mem _ (mem_closedBall_self zero_le_one))
    ⟨0, mem_closedBall_self zero_le_one, e.symm⟩

/-- Morphisms of one weight represented by isotopic homeomorphisms are equal. -/
theorem morphism_eq_of_isotopic {f g : Morphism T T}
    {a b : DiscHomeo (_root_.Equiv.refl T.index)} (hab : Isotopic a b) (hf : f.IsRepresentedBy a.1)
    (hg : g.IsRepresentedBy b.1) (hw : f.weight = g.weight) : f = g := by
  have hpf := perm_eq_refl hf a.2
  have hpg := perm_eq_refl hg b.2
  obtain ⟨p, c, w⟩ := f
  obtain ⟨q, d, w'⟩ := g
  obtain rfl : p = _root_.Equiv.refl T.index := hpf
  obtain rfl : q = _root_.Equiv.refl T.index := hpg
  obtain rfl : w = w' := hw
  obtain ⟨h₁, e₁⟩ := hf
  obtain ⟨h₂, e₂⟩ := hg
  congr 1
  exact (e₁.symm.trans (Quot.sound hab)).trans e₂

end BordismPresentation.ModularFunctor

end
