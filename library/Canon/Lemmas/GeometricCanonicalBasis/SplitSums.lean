import Canon.Lemmas.GeometricCanonicalBasis.FlagBasic
import Canon.Lemmas.GeometricCanonicalBasis.SplitFlag
import Canon.Lemmas.GeometricCanonicalBasis.SplitRepresentation

/-!
# Sums of lines

A decomposition into lines gives a morphism to a scheme of flags with many steps, and we may forget
all steps but the first one. The result only depends on the representation and on the sums of the
lines at the vertices.

## Main results

* `hom_flagScheme_ext_two`: a morphism to a scheme of flags with two quotients is determined by the
  representation and by one step of the flags.
* `comp_comp_eq_of_sum_splitLine_eq`: the morphisms only depend on the sums of the lines.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- The sum of all summands but the first one is the image of the sum of their projections. -/
theorem summandStep_cons {R : Type*} [CommRing R] {n N : ℕ} {e g : Matrix (Fin N) (Fin N) R}
    {f : Fin n → Matrix (Fin N) (Fin N) R} (he : ∑ r, f r = e) (hf : ∀ r, e * f r = f r) :
    summandStep (Fin.cons g f : Fin (n + 1) → Matrix (Fin N) (Fin N) R) 1 =
      Submodule.span R (Set.range e.col) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨⟨s, a⟩, hs, rfl⟩
    obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.2 (Fin.pos_iff_ne_zero.1 hs)
    rw [← Matrix.range_mulVecLin]
    exact ⟨(f r).col a, congrArg (fun M : Matrix (Fin N) (Fin N) R => M.col a) (hf r)⟩
  · rintro _ ⟨a, rfl⟩
    have : e.col a = ∑ r, (f r).col a := by
      ext b
      simp [← he, Matrix.sum_apply]
    rw [SetLike.mem_coe, this]
    exact Submodule.sum_mem _ fun r _ => Submodule.subset_span ⟨(r.succ, a), by simp, rfl⟩

/-- The inverse image of a flag that is given by matrices is given by the inverse images of these.
-/
theorem BundleFlag.pullback_sub_eq_summandStep {T T' : Scheme.{u}} {m n : ℕ} {μ : Fin m → ℕ}
    {V : BundleFlag n μ T} {G : Fin m → Matrix (Fin n) (Fin n) Γ(T, ⊤)} {r : Fin (m + 1)}
    (h : ∀ t, V.sub t r = summandStep (fun s => (G s).map (T.presheaf.germ ⊤ t trivial)) r)
    (g : T' ⟶ T) (t : T') : (V.pullback g).sub t r =
      summandStep (fun s => ((G s).map g.appTop).map (T'.presheaf.germ ⊤ t trivial)) r := by
  change Submodule.span _ ((g.stalkMap t ∘ ·) '' (V.sub (g t) r : Set (Fin n → _))) = _
  rw [h]
  refine (span_comp_image_span (g.stalkMap t).hom _).trans ?_
  rw [Set.image_image]
  refine congrArg _ (Set.image_congr fun p _ => funext fun a => ?_)
  exact Scheme.Hom.germ_stalkMap_apply g ⊤ t trivial _

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {N n : ℕ}

/-- A morphism to a scheme of flags with two quotients is determined by the representation and by
the step between them. -/
theorem hom_flagScheme_ext_two {T : Scheme.{u}} {d : I → ℕ} {ν : Fin 2 → I → ℕ}
    {f g : T ⟶ flagScheme out inn k d ν}
    (h : f ≫ flagMap out inn k d ν = g ≫ flagMap out inn k d ν)
    (h' : ∀ i t, (flagPoint f i).sub t 1 = (flagPoint g i).sub t 1) : f = g := by
  refine hom_flagScheme_ext h fun i => BundleFlag.ext (funext fun t => funext fun r => ?_)
  obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = Fin.last 2 :=
    (by decide : ∀ r : Fin (2 + 1), r = 0 ∨ r = 1 ∨ r = Fin.last 2) r
  · rw [BundleFlag.sub_zero, BundleFlag.sub_zero]
  · exact h' i t
  · rw [BundleFlag.sub_last, BundleFlag.sub_last]

open Classical in
/-- If all steps but the first one are forgotten, the step that remains at a vertex is the image of
the sum of the lines at this vertex. -/
theorem sub_flagPoint_comp_comp {w : Fin n → I} {ρ : Ω → Fin n → Fin n → Prop}
    {ν : Fin (n + 1) → I → ℕ} {μ : Fin 2 → I → ℕ}
    {a : splitScheme out inn k N w ρ ⟶ flagScheme out inn k (fun _ => N) ν}
    {g : I → Matrix (Fin N) (Fin N) Γ(splitScheme out inn k N w ρ, ⊤)}
    (ha : ∀ i t r, (flagPoint a i).sub t r = summandStep (fun s : Fin (n + 1) =>
        ((Fin.cons (g i) fun q => if w q = i then splitLine out inn k N w ρ q else 0 :
            Fin (n + 1) → Matrix (Fin N) (Fin N) _) s).map
              ((splitScheme out inn k N w ρ).presheaf.germ ⊤ t trivial)) r)
    {q : flagScheme out inn k (fun _ => N) ν ⟶ flagScheme out inn k (fun _ => N) μ}
    (hq : ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ flagScheme out inn k (fun _ => N) ν) (i : I) (x : T),
      (flagPoint (g ≫ q) i).sub x 1 = (flagPoint g i).sub x 1)
    {T : Scheme.{u}} (y : T ⟶ splitScheme out inn k N w ρ) (i : I) (t : T) :
    (flagPoint (y ≫ a ≫ q) i).sub t 1 = Submodule.span _ (Set.range
      ((∑ r with w r = i, (splitLine out inn k N w ρ r).map y.appTop).map
        (T.presheaf.germ ⊤ t trivial)).col) := by
  rw [← Category.assoc, hq, flagPoint_comp]
  refine (BundleFlag.pullback_sub_eq_summandStep (fun t => ha i t 1) y t).trans ?_
  let f := splitLine out inn k N w ρ
  let φ := ((T.presheaf.germ ⊤ t trivial).hom.comp y.appTop.hom).mapMatrix (m := Fin N)
  have h := isSplitting_splitLine out inn k N w ρ
  have he : ∑ r, φ (if w r = i then f r else 0) =
      (∑ r with w r = i, (f r).map y.appTop).map (T.presheaf.germ ⊤ t trivial) := by
    rw [← map_sum, ← Finset.sum_filter, map_sum]
    exact (map_sum (T.presheaf.germ ⊤ t trivial).hom.mapMatrix _ _).symm
  have hf (r : Fin n) : (∑ r, φ (if w r = i then f r else 0)) * φ (if w r = i then f r else 0) =
      φ (if w r = i then f r else 0) := by
    rw [← map_sum, ← map_mul, Finset.sum_mul, Finset.sum_eq_single r]
    · split_ifs
      · rw [(h.isLine r).mul_self]
      · rw [zero_mul]
    · intro s _ hs
      split_ifs with h₁ h₂
      · exact h.mul_eq_zero s r hs (h₁.trans h₂.symm)
      all_goals simp
    · simp
  refine Eq.trans (congrArg (summandStep · 1) (funext fun s => ?_))
    (summandStep_cons (g := φ (g i)) he (he ▸ hf))
  induction s using Fin.cases <;> rfl

open Classical in
/-- The morphisms to a scheme of flags with two quotients that decompositions into lines give only
depend on the representation and on the sums of the lines at the vertices. -/
theorem comp_comp_eq_of_sum_splitLine_eq {w w' : Fin n → I} {ρ ρ' : Ω → Fin n → Fin n → Prop}
    {ν ν' : Fin (n + 1) → I → ℕ} {μ : Fin 2 → I → ℕ}
    {a : splitScheme out inn k N w ρ ⟶ flagScheme out inn k (fun _ => N) ν}
    {g : I → Matrix (Fin N) (Fin N) Γ(splitScheme out inn k N w ρ, ⊤)}
    (ha : a ≫ flagMap out inn k _ _ = splitMap out inn k N w ρ ∧
      ∀ i t r, (flagPoint a i).sub t r = summandStep (fun s : Fin (n + 1) =>
        ((Fin.cons (g i) fun q => if w q = i then splitLine out inn k N w ρ q else 0 :
            Fin (n + 1) → Matrix (Fin N) (Fin N) _) s).map
              ((splitScheme out inn k N w ρ).presheaf.germ ⊤ t trivial)) r)
    {a' : splitScheme out inn k N w' ρ' ⟶ flagScheme out inn k (fun _ => N) ν'}
    {g' : I → Matrix (Fin N) (Fin N) Γ(splitScheme out inn k N w' ρ', ⊤)}
    (ha' : a' ≫ flagMap out inn k _ _ = splitMap out inn k N w' ρ' ∧
      ∀ i t r, (flagPoint a' i).sub t r = summandStep (fun s : Fin (n + 1) =>
        ((Fin.cons (g' i) fun q => if w' q = i then splitLine out inn k N w' ρ' q else 0 :
            Fin (n + 1) → Matrix (Fin N) (Fin N) _) s).map
              ((splitScheme out inn k N w' ρ').presheaf.germ ⊤ t trivial)) r)
    {q : flagScheme out inn k (fun _ => N) ν ⟶ flagScheme out inn k (fun _ => N) μ}
    (hq₁ : q ≫ flagMap out inn k _ _ = flagMap out inn k _ _)
    (hq₂ : ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ flagScheme out inn k (fun _ => N) ν) (i : I) (x : T),
      (flagPoint (g ≫ q) i).sub x 1 = (flagPoint g i).sub x 1)
    {q' : flagScheme out inn k (fun _ => N) ν' ⟶ flagScheme out inn k (fun _ => N) μ}
    (hq₁' : q' ≫ flagMap out inn k _ _ = flagMap out inn k _ _)
    (hq₂' : ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ flagScheme out inn k (fun _ => N) ν') (i : I) (x : T),
      (flagPoint (g ≫ q') i).sub x 1 = (flagPoint g i).sub x 1)
    {T : Scheme.{u}} {y : T ⟶ splitScheme out inn k N w ρ} {y' : T ⟶ splitScheme out inn k N w' ρ'}
    (hy : y ≫ splitMap out inn k N w ρ = y' ≫ splitMap out inn k N w' ρ')
    (hy' : ∀ i, ∑ r with w r = i, (splitLine out inn k N w ρ r).map y.appTop =
      ∑ r with w' r = i, (splitLine out inn k N w' ρ' r).map y'.appTop) :
    y ≫ a ≫ q = y' ≫ a' ≫ q' := by
  refine hom_flagScheme_ext_two ?_ fun i t => ?_
  · simp only [Category.assoc, hq₁, hq₁', ha.1, ha'.1, hy]
  · rw [sub_flagPoint_comp_comp ha.2 hq₂, sub_flagPoint_comp_comp ha'.2 hq₂', hy']

end ComparisonTheorems.GeometricCanonicalBasis
