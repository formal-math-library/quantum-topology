/-
Systems of orientations of biholomorphic diagrams placed in a manifold.
-/
import Canon.Lemmas.FloerApplications.Sutured.OpenPiece
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.MovedPlacement
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.HeegaardFloer.AdmissibleCongr
import Canon.Lemmas.HeegaardFloer.Conjugation.Paths
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.PulledSystem

/-!
# Systems of orientations of biholomorphic placed diagrams

A homeomorphism of a manifold that changes every map to the circle by a square, and restricts to a
biholomorphism of the surfaces of two diagrams placed in the manifold, pulls the systems of
orientations of the second diagram back to the first one.  The differences are kept, as
homomorphisms on the first cohomology of the manifold, and intertwined paths have the same signed
counts.

## Main definitions

* `FurtherProofs.ContactClass.pointedCount`: the signed counts of a pointed diagram.
* `FurtherProofs.ContactClass.HaveSameSigns`: placed diagrams whose systems of orientations
  correspond, with their differences and signed counts.
* `FurtherProofs.ContactClass.IsMovedBy e h`: placed diagrams that correspond.

## Main results

* `FurtherProofs.ContactClass.IsMovedBy.haveSameSigns`: they have the same signs.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
open FloerAnalysis.Degeneration (Cls)
open FloerAnalysis.Orientation (HasSignRatio IsTamedPath)
open FloerAnalysis.Transport (symMap generatorMap classMap)

noncomputable section

namespace FurtherProofs.ContactClass

section Surfaces

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'} {a b : Fin d → Set S} {a' b' : Fin d → Set S'}
  {π ρ : Equiv.Perm (Fin d)}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}

/-- A biholomorphism carries tamed paths to tamed paths. -/
theorem isTamedPath_pullbackPath (ha : ∀ k, a' k = σ '' a (π k)) (hb : ∀ k, b' k = σ '' b (ρ k))
    (hJ : IsTamedPath (torus a) (torus b) J) :
    IsTamedPath (torus a') (torus b') (pullbackPath (realDiffeomorph (symMap σ)).symm J) := by
  have hΦ := intertwines_pullbackPath (realDiffeomorph (symMap (d := d) σ)).symm J
  exact FarFloer.Sutured.isTamedPath_of_intertwines
    (Φ := (symMap (d := d) σ).symm.toHomeomorph.toOpenPartialHomeomorph)
    ((symMap σ).symm.mdifferentiable (by simp)).mdifferentiableOn
    (Transport.mapsTo_symMap_symm ha) (Transport.mapsTo_symMap_symm hb) (fun s x _ v => hΦ s x v)
    ((isAlmostComplexPath_iff hΦ).1 hJ.1) hJ rfl
    (realDiffeomorph (symMap σ)).symm.contMDiff.contMDiffOn
    (realDiffeomorph (symMap σ)).contMDiff.contMDiffOn

/-- The path to which a biholomorphism carries another one is the one that it intertwines with
it. -/
theorem eqOn_pullbackPath (h : IntertwinesPaths σ J J') :
    EqOn (pullbackPath (realDiffeomorph (symMap (d := d) σ)).symm J) J' (Icc 0 1) := by
  obtain ⟨F, hF, hFJ⟩ := h
  obtain rfl : F = realDiffeomorph (symMap (d := d) σ) := eq_of_forall_carries hF fun x => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact ⟨p, Equiv.refl _, rfl, (Transport.symMap_mk σ p).symm⟩
  have hΦ := (intertwines_pullbackPath (realDiffeomorph (symMap (d := d) σ)).symm J).symm
  refine fun r hr => funext fun y => ContinuousLinearMap.ext fun v => ?_
  obtain ⟨x, rfl⟩ := (realDiffeomorph (symMap (d := d) σ)).surjective y
  obtain ⟨w, rfl⟩ := mfderiv_surjective (realDiffeomorph (symMap (d := d) σ)) x v
  exact (hΦ r x w).symm.trans (hFJ r hr x w)

/-- The identity intertwines a path with itself. -/
theorem intertwinesPaths_refl (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    IntertwinesPaths (Homeomorph.refl S) J J := by
  refine ⟨id, fun x => ?_, fun r _ x v => by simp only [mfderiv_id]; rfl⟩
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  exact ⟨p, Equiv.refl _, rfl, rfl⟩

end Surfaces

/-- The signed number of discs of a pointed diagram of index one with a given multiplicity at a
basepoint, for a system for all tamed paths. -/
abbrev pointedCount {D : PointedDiagram} (õ : TamedOrientations D) (m : Fin D.k)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (x y : D.Generator) (n : ℤ) : ℤ :=
  AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ D.lower)
    (range ∘ D.upper) (D.w m) J x.1 y.1
    (fun φ O => CoherentOrientation.diskSign õ (x := x) (y := y) J φ O) n

variable {Y : Type} [TopologicalSpace Y] {P Q R : PlacedSet Y} {G : Type*}

section

variable [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- The placed diagrams `P` and `Q` of one basepoint each, with paths and generators labelled by
`G`, *have the same signs*: some map of the systems of orientations keeps the differences and the
signed counts between the labelled generators.  Basepoints are not matched: with several ones the
counts at every basepoint of `P` and at every one of `Q` would have to agree, which even `Q = P` can
fail. -/
def HaveSameSigns (P Q : PlacedSet Y)
    (J : EndomorphismPath 𝓘(ℝ, Fin P.diagram.d → ℂ)
      (SymmetricProductSpace P.diagram.Surface P.diagram.d))
    (J' : EndomorphismPath 𝓘(ℝ, Fin Q.diagram.d → ℂ)
      (SymmetricProductSpace Q.diagram.Surface Q.diagram.d))
    (a : G → P.diagram.Generator) (b : G → Q.diagram.Generator) : Prop :=
  ∃ μ : TamedOrientations P.diagram → TamedOrientations Q.diagram,
    (∀ õ õ' δ, HasTamedDifference P õ õ' δ → HasTamedDifference Q (μ õ) (μ õ') δ) ∧
      ∀ õ g g' m m' n, pointedCount (μ õ) m' J' (b g) (b g') n = pointedCount õ m J (a g) (a g') n

end

/-- The homeomorphism `e` of the manifold *moves* the placed diagram `P` to `Q`, both of one
basepoint: it changes every map to the circle by a square, carries bodies to bodies, and restricts
to the biholomorphism `h` of the surfaces, which carries circles, basepoint and generators. -/
structure IsMovedBy (e : Y ≃ₜ Y) (h : P.diagram.Surface ≃ₜ Q.diagram.Surface) : Prop where
  square : ∀ θ : C(Y, Circle), ∃ u : C(Y, Circle), ∀ y, θ (e y) = θ y * (u y * u y)
  lowerBody : Q.lowerBody = e '' P.lowerBody
  upperBody : Q.upperBody = e '' P.upperBody
  map : Q.map ∘ h = e ∘ P.map
  isEmbedding : Topology.IsEmbedding P.map
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h
  mdifferentiable_symm : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm
  lower : range (fun i => range (h ∘ P.diagram.lower i)) = range (range ∘ Q.diagram.lower)
  upper : range (fun i => range (h ∘ P.diagram.upper i)) = range (range ∘ Q.diagram.upper)
  basepoint : ∀ m m', Q.diagram.w m' = h (P.diagram.w m)
  mem_gens : ∀ (x : P.diagram.Generator) (x' : Q.diagram.Generator), Carries h x.1 x'.1 →
    (x ∈ P.gens ↔ x' ∈ Q.gens)

variable {J : EndomorphismPath 𝓘(ℝ, Fin P.diagram.d → ℂ)
    (SymmetricProductSpace P.diagram.Surface P.diagram.d)}
  {J' : EndomorphismPath 𝓘(ℝ, Fin Q.diagram.d → ℂ)
    (SymmetricProductSpace Q.diagram.Surface Q.diagram.d)}
  {J'' : EndomorphismPath 𝓘(ℝ, Fin R.diagram.d → ℂ)
    (SymmetricProductSpace R.diagram.Surface R.diagram.d)}
  {a : G → P.diagram.Generator} {b : G → Q.diagram.Generator} {c : G → R.diagram.Generator}
  {e : Y ≃ₜ Y} {h : P.diagram.Surface ≃ₜ Q.diagram.Surface}

/-- Diagrams with the same signs as a third one have the same signs. -/
theorem HaveSameSigns.trans (H : HaveSameSigns P Q J J' a b) (H' : HaveSameSigns Q R J' J'' b c)
    (hk : 0 < Q.diagram.k) : HaveSameSigns P R J J'' a c := by
  obtain ⟨μ, hμ, hc⟩ := H
  obtain ⟨ν, hν, hc'⟩ := H'
  exact ⟨ν ∘ μ, fun õ õ' δ hd => hν _ _ δ (hμ õ õ' δ hd), fun õ g g' m m' n =>
    (hc' (μ õ) g g' ⟨0, hk⟩ m' n).trans (hc õ g g' m ⟨0, hk⟩ n)⟩

/-- The labels of the generators may be changed. -/
theorem HaveSameSigns.comp {G' : Type*} (H : HaveSameSigns P Q J J' a b) (f : G' → G) :
    HaveSameSigns P Q J J' (a ∘ f) (b ∘ f) := by
  obtain ⟨μ, hμ, hc⟩ := H
  exact ⟨μ, hμ, fun õ g g' => hc õ (f g) (f g')⟩

/-- The second surface is embedded too. -/
theorem IsMovedBy.isEmbedding_map (H : IsMovedBy e h) : Topology.IsEmbedding Q.map := by
  have : Q.map = e ∘ P.map ∘ h.symm := funext fun p => by
    simpa using congrFun H.map (h.symm p)
  exact this ▸ e.isEmbedding.comp (H.isEmbedding.comp h.symm.isEmbedding)

/-- The inverse homeomorphism moves the second placed diagram back. -/
theorem IsMovedBy.symm (H : IsMovedBy e h) : IsMovedBy e.symm h.symm := by
  have hback : ∀ {n m : ℕ} {c : Fin n → Circle → P.diagram.Surface}
      {c' : Fin m → Circle → Q.diagram.Surface},
      range (fun i => range (h ∘ c i)) = range (range ∘ c') →
        range (fun i => range (h.symm ∘ c' i)) = range (range ∘ c) := fun {n m c c'} hc => by
    calc range (fun i => range (h.symm ∘ c' i))
        = image h.symm '' range (range ∘ c') := by
          rw [← range_comp]
          exact congrArg range (funext fun i => range_comp h.symm (c' i))
      _ = range (range ∘ c) := by
          rw [← hc, ← range_comp]
          refine congrArg range (funext fun i => ?_)
          simp [Function.comp_def, ← range_comp]
  have hm : P.map ∘ h.symm = e.symm ∘ Q.map := funext fun p => by
    refine e.injective ((congrFun H.map (h.symm p)).symm.trans ?_)
    simp
  have hbody : ∀ s : Set Y, s = e.symm '' (e '' s) := fun s => by simp [image_image]
  refine ⟨fun θ => ?_, H.lowerBody ▸ hbody _, H.upperBody ▸ hbody _, hm, H.isEmbedding_map,
    H.mdifferentiable_symm, H.mdifferentiable, hback H.lower, hback H.upper, fun m m' => ?_,
    fun x x' hx => (H.mem_gens x' x hx.symm).symm⟩
  · obtain ⟨u, hu⟩ := H.square θ
    refine ⟨(u.comp ⟨e.symm, e.symm.continuous⟩)⁻¹, fun y => ?_⟩
    have := hu (e.symm y)
    rw [e.apply_symm_apply] at this
    simp only [this, ContinuousMap.inv_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    group
  · rw [H.basepoint m' m, h.symm_apply_apply]

/-- **Moved diagrams have the same signs**, at tamed paths that the map of the surfaces
intertwines. -/
theorem IsMovedBy.haveSameSigns (H : IsMovedBy e h) (hk : P.diagram.k = 1) (hk' : Q.diagram.k = 1)
    (hJ : IsTamedPath (torus (range ∘ P.diagram.lower)) (torus (range ∘ P.diagram.upper)) J)
    (hJ' : IsTamedPath (torus (range ∘ Q.diagram.lower)) (torus (range ∘ Q.diagram.upper)) J')
    (hJJ : IntertwinesPaths h J J') (hab : ∀ g, Carries h (a g).1 (b g).1) :
    HaveSameSigns Q P J' J b a := by
  have hemb' := H.isEmbedding_map
  obtain ⟨D, HL, HU, ι, G₁⟩ := P
  obtain ⟨D', HL', HU', ι', G₂⟩ := Q
  obtain ⟨hsq, hlow, hup, hmap, hemb, hh, hh', hl, hu, hw, hgen⟩ := H
  dsimp only at *
  subst hlow hup
  have hgd := D.d_add_one
  have hgd' := D'.d_add_one
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo, up, w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := D'
  have hdd : d' = D.d := by
    obtain ⟨τ, -⟩ := Transport.exists_equiv_of_range_eq
      (f := fun i => range (h ∘ D.lower i)) (fun i i' hii' =>
        Transport.injective_range_of_disjoint D.lower_disjoint (h.injective.image_injective (by
          simpa only [range_comp] using hii')))
      (Transport.injective_range_of_disjoint hld') hl
    exact Fin.equiv_iff_eq.1 ⟨τ⟩
  subst hdd
  dsimp only at *
  let σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S' :=
    ⟨h.toEquiv, (Transport.contMDiff_omega hh).of_le le_top,
      (Transport.contMDiff_omega hh').of_le le_top⟩
  have hσ : Injective σ := σ.injective
  obtain ⟨π, ha⟩ := Transport.exists_perm_of_range_eq hσ D.lower_disjoint hld' hl
  obtain ⟨ρ, hb⟩ := Transport.exists_perm_of_range_eq hσ D.upper_disjoint hud' hu
  have hcar : ∀ x : D.Generator, Carries h x.1 (generatorMap ha hb x).1 := fun x => by
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x.1
    refine ⟨p, Equiv.refl _, hp, ?_⟩
    rw [Transport.coe_generatorMap, ← hp, Transport.symMap_mk]
    rfl
  have hoff : ∀ p, σ p ∈ offCurves (range ∘ lo) (range ∘ up) →
      p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun p hp hq => hp <| by
    rcases hq with hq | hq <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    · exact Or.inl (mem_iUnion.2 ⟨π.symm i, by
        rw [ha, π.apply_symm_apply]
        exact mem_image_of_mem σ hi⟩)
    · exact Or.inr (mem_iUnion.2 ⟨ρ.symm i, by
        rw [hb, ρ.apply_symm_apply]
        exact mem_image_of_mem σ hi⟩)
  have hac : ∀ K ∈ {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
      IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) K},
      IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) K := fun K hK => hK.1
  have hP : MapsTo (pullbackPath (realDiffeomorph (symMap (d := D.d) σ)).symm)
      {K | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) K}
      {K | IsTamedPath (torus (range ∘ lo)) (torus (range ∘ up)) K} :=
    fun K hK => isTamedPath_pullbackPath ha hb hK
  refine ⟨fun õ => pulledSystem ha hb hac hP õ, fun õ õ' δ hd x hx φ T θ hc hm hθ =>
    hasSignRatio_pulledSystem ha hb hac hP ?_, fun õ g g' m m' n => ?_⟩
  · obtain ⟨u, hu'⟩ := hsq θ
    rw [FloerTheory.map_eq_of_mul_square (θ := θ.comp ⟨e.symm, e.symm.continuous⟩) (θ' := θ)
      (u := u.comp ⟨e.symm, e.symm.continuous⟩) δ fun y => by simpa using hu' (e.symm y)]
    have hmult := fun (p : D.Surface) (n : ℤ) =>
      Transport.isClassMultiplicity_classMap_iff ha hb p φ n
    refine hd (generatorMap ha hb x) ((hgen x _ (hcar x)).1 hx) (classMap ha hb x.1 x.1 φ)
      (T ∘ e.symm) _ (hc.imp (fun h0 m => ?_) fun h1 => ?_) (fun p hp => ?_)
      ((FloerTheory.isDual_image_homeomorph e hθ).congr_range
        (fun i => e.isEmbedding.comp (hemb.comp (D.lower_isSmoothEmbedding i).isEmbedding))
        (fun i => hemb'.comp (hls' i).isEmbedding)
        (fun i => e.isEmbedding.comp (hemb.comp (D.upper_isSmoothEmbedding i).isEmbedding))
        (fun i => hemb'.comp (hus' i).isEmbedding) (τ := π) (σ := ρ) (fun i => ?_) fun i => ?_)
    · have m₀ : Fin D.k := ⟨0, hk ▸ one_pos⟩
      show IsClassMultiplicity _ _ (w' m) _ 0
      rw [hw m₀ m]
      exact (hmult _ 0).2 (h0 m₀)
    · change D.genus = 1 at h1
      show g' = 1
      change k' = 1 at hk'
      change D.k = 1 at hk
      change D.d + 1 = g' + k' at hgd'
      omega
    · obtain ⟨q, rfl⟩ := σ.surjective p
      refine (hmult q _).2 ?_
      show IsClassMultiplicity _ _ q φ (T (e.symm (ι' (h q))))
      rw [show ι' (h q) = e (ι q) from congrFun hmap q, e.symm_apply_apply]
      exact hm q (hoff q hp)
    · show range (ι' ∘ lo i) = range (e ∘ ι ∘ D.lower (π i))
      rw [range_comp, show range (lo i) = σ '' range (D.lower (π i)) from ha i, ← image_comp,
        show ι' ∘ σ = e ∘ ι from hmap, ← range_comp, Function.comp_assoc]
    · show range (ι' ∘ up i) = range (e ∘ ι ∘ D.upper (ρ i))
      rw [range_comp, show range (up i) = σ '' range (D.upper (ρ i)) from hb i, ← image_comp,
        show ι' ∘ σ = e ∘ ι from hmap, ← range_comp, Function.comp_assoc]
  · have key := count_pulledSystem ha hb hac hP õ hJ hJ' (eqOn_pullbackPath hJJ) (D.w m') (a g)
      (a g') n
    have hgb : ∀ g, generatorMap ha hb (a g) = b g := fun g =>
      Subtype.ext (Carries.unique (hcar (a g)) (hab g))
    rw [hgb, hgb, show σ (D.w m') = w' m from (hw m' m).symm] at key
    exact key

end FurtherProofs.ContactClass

end
