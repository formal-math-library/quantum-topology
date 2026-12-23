/-
The exact triangle of a complex with two parts, sorted by generators.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.ExactTriangle
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.StateBlocks

/-!
# Complexes with two parts

A map that goes from every part of a complex to larger ones respects the smallest part, as a
quotient, and the largest part, as a subspace.  If there are only these two parts, then the
cohomologies of the parts and of the whole complex form an exact triangle.

## Main results

* `SymplecticKhovanov.IsTriangular.comp_lmapDomain`: the largest part.
* `SymplecticKhovanov.IsTriangular.lcomapDomain_comp`: the smallest part.
* `SymplecticKhovanov.IsTriangular.isTriangle`: the exact triangle.
-/

open Function SeidelSmith

namespace SymplecticKhovanov

attribute [local instance] DottedSpace.addCommGroup DottedSpace.module

variable {S : Type*} {I I' : S → Type*} {G G' : Type*} {e : (Σ s, I s) ≃ G} {e' : (Σ s, I' s) ≃ G'}

/-- The generators over one part are different. -/
theorem injective_part (e : (Σ s, I s) ≃ G) (s : S) : Injective fun x => e ⟨s, x⟩ :=
  e.injective.comp sigma_mk_injective

variable [PartialOrder S]

section Parts

variable {K : Type*} [Field K] {deg : G → ℤ} {deg' : G' → ℤ} {r : ℤ}
  {f : (G →₀ K) →ₗ[K] (G' →₀ K)} {f₀ : ∀ s, (I s →₀ K) →ₗ[K] (I' s →₀ K)}

/-- **The largest part** is a subspace that the map respects. -/
theorem IsTriangular.comp_lmapDomain (h : IsTriangular e e' deg deg' r f f₀) {s : S}
    (hs : ∀ t, s ≤ t → t = s) : f ∘ₗ Finsupp.lmapDomain K K (fun x => e ⟨s, x⟩) =
      Finsupp.lmapDomain K K (fun x => e' ⟨s, x⟩) ∘ₗ f₀ s := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun g => ?_)
  obtain ⟨⟨t, y⟩, rfl⟩ := e'.surjective g
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  by_cases ht : t = s
  · subst ht
    rw [h.part_eq, Finsupp.mapDomain_apply (injective_part e' t)]
  · rw [Finsupp.mapDomain_of_notMem_range]
    · exact of_not_not fun h0 => ht (hs _ (h.entries _ _ h0).1)
    · rintro ⟨z, hz⟩
      exact ht (congrArg Sigma.fst (e'.injective hz)).symm

/-- **The smallest part** is a quotient that the map respects. -/
theorem IsTriangular.lcomapDomain_comp (h : IsTriangular e e' deg deg' r f f₀) {s : S}
    (hs : ∀ t, t ≤ s → t = s) : Finsupp.lcomapDomain (R := K) _ (injective_part e' s) ∘ₗ f =
      f₀ s ∘ₗ Finsupp.lcomapDomain (R := K) _ (injective_part e s) := by
  refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  obtain ⟨⟨t, x⟩, rfl⟩ := e.surjective g
  have h1 : f (Finsupp.single (e ⟨t, x⟩) 1) (e' ⟨s, y⟩) =
      f₀ s (Finsupp.comapDomain (fun x => e ⟨s, x⟩) (Finsupp.single (e ⟨t, x⟩) 1)
        (injective_part e s).injOn) y := by
    by_cases ht : t = s
    · subst ht
      rw [h.part_eq, Finsupp.comapDomain_single]
    · have h0 : Finsupp.comapDomain (fun x => e ⟨s, x⟩) (Finsupp.single (e ⟨t, x⟩) (1 : K))
          (injective_part e s).injOn = 0 := Finsupp.ext fun z => by
        rw [Finsupp.comapDomain_apply, Finsupp.single_eq_of_ne]
        · rfl
        · exact fun h => ht (congrArg Sigma.fst (e.injective h)).symm
      rw [h0, map_zero]
      exact of_not_not fun h0 => ht (hs _ (h.entries _ _ h0).1)
  exact h1

end Parts

variable {F : Type} [Field F] {deg : G → ℤ}

/-- **The exact triangle of a complex with two parts.**  The degrees of the cohomologies are smaller
by `n`. -/
theorem IsTriangular.isTriangle {d : (G →₀ F) →ₗ[F] (G →₀ F)}
    {d₀ : ∀ s, (I s →₀ F) →ₗ[F] (I s →₀ F)}
    (hd : IsTriangular e e deg deg 1 d d₀) (hdd : ∀ x, d (d x) = 0) {s t : S} (hne : s < t)
    (hst : ∀ u, u = s ∨ u = t) {n : ℤ} {U V W : DottedSpace F} {q₀ : (I s →₀ F) →ₗ[F] U.carrier}
    (hU : U.IsClassMap (fun k => Finsupp.supported F F {x | deg (e ⟨s, x⟩) = k + n}) (d₀ s) q₀)
    {q₁ : (I t →₀ F) →ₗ[F] V.carrier}
    (hV : V.IsClassMap (fun k => Finsupp.supported F F {x | deg (e ⟨t, x⟩) = k + n}) (d₀ t) q₁)
    {q : (G →₀ F) →ₗ[F] W.carrier}
    (hW : W.IsClassMap (fun k => Finsupp.supported F F {x | deg x = k + n}) d q)
    (hX : ∀ p, ∃ X₀ X, IsTriangular e e deg deg 2 X X₀ ∧ U.IsDot (d₀ s) q₀ p (X₀ s) ∧
      V.IsDot (d₀ t) q₁ p (X₀ t) ∧ W.IsDot d q p X ∧ ∀ x, X (d x) = d (X x)) :
    U.IsTriangle V W := by
  have hs : ∀ u, u ≤ s → u = s := fun u hu => (hst u).resolve_right fun h => (h ▸ hu).not_gt hne
  have ht : ∀ u, t ≤ u → u = t := fun u hu => (hst u).resolve_left fun h => (h ▸ hu).not_gt hne
  have hi := injective_part e
  have hout (u u' : S) (huu : u ≠ u') (x : I u' →₀ F) (y : I u) :
      Finsupp.mapDomain (fun x => e ⟨u', x⟩) x (e ⟨u, y⟩) = 0 := by
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨z, hz⟩
    exact huu (congrArg Sigma.fst (e.injective hz)).symm
  have hmap (u : S) (k : ℤ) (x : I u →₀ F)
      (hx : x ∈ Finsupp.supported F F {x | deg (e ⟨u, x⟩) = k}) :
      Finsupp.lmapDomain F F (fun x => e ⟨u, x⟩) x ∈ Finsupp.supported F F {x | deg x = k} := by
    refine (Finsupp.mem_supported' F _).2 fun g hg => ?_
    obtain ⟨⟨u', y⟩, rfl⟩ := e.surjective g
    by_cases h : u' = u
    · subst h
      exact (Finsupp.mapDomain_apply (hi u') x y).trans ((Finsupp.mem_supported' F x).1 hx y hg)
    · exact hout _ _ h x y
  refine DottedSpace.isTriangle_of_parts hU hV hW (Finsupp.lmapDomain F F fun x => e ⟨t, x⟩)
    (Finsupp.lcomapDomain _ (hi t)) (Finsupp.lmapDomain F F fun x => e ⟨s, x⟩)
    (Finsupp.lcomapDomain _ (hi s)) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_)
    (fun k x hx => ?_) (fun k x hx => ?_) (fun k x hx => ?_) (fun k x hx => ?_) (fun k x hx => ?_)
    hdd (fun x => ?_) (fun x => ?_) fun p => ?_
  · exact Finsupp.ext fun y => Finsupp.mapDomain_apply (hi t) x y
  · exact Finsupp.ext fun y => Finsupp.mapDomain_apply (hi s) x y
  · exact Finsupp.ext fun y => hout s t hne.ne x y
  · refine Finsupp.ext fun g => ?_
    obtain ⟨⟨u, y⟩, rfl⟩ := e.surjective g
    rw [Finsupp.add_apply]
    obtain rfl | rfl := hst u
    · exact (congrArg₂ (· + ·) (hout _ _ hne.ne _ _) (Finsupp.mapDomain_apply (hi u) _ y)).trans
        (zero_add _)
    · exact (congrArg₂ (· + ·) (Finsupp.mapDomain_apply (hi u) _ y) (hout _ _ hne.ne' _ _)).trans
        (add_zero _)
  · exact hmap t _ x hx
  · exact (Finsupp.mem_supported' F _).2 fun y hy => (Finsupp.mem_supported' F x).1 hx _ hy
  · exact hmap s _ x hx
  · exact (Finsupp.mem_supported' F _).2 fun y hy => (Finsupp.mem_supported' F x).1 hx _ hy
  · refine (?_ : Finsupp.supported F F {x | deg x = k + n} ≤
      (Finsupp.supported F F {x | deg x = k + 1 + n}).comap d) hx
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    refine (Finsupp.mem_supported' F _).2 fun g' hg' => of_not_not fun h0 => hg' ?_
    obtain ⟨x, rfl⟩ := e.surjective g
    obtain ⟨y, rfl⟩ := e.surjective g'
    rw [Set.mem_ofPred, (hd.entries x y h0).2, hg, add_right_comm]
  · exact LinearMap.congr_fun (hd.comp_lmapDomain ht) x
  · exact LinearMap.congr_fun (hd.lcomapDomain_comp hs) x
  · obtain ⟨X₀, X, h, h0, h1, h2, h3⟩ := hX p
    exact ⟨_, _, X, h0, h1, h2, h3, LinearMap.congr_fun (h.comp_lmapDomain ht),
      LinearMap.congr_fun (h.lcomapDomain_comp hs)⟩

end SymplecticKhovanov
