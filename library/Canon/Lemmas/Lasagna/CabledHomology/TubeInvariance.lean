/-
Cabled homology along isotopies of tubes.
-/
import Canon.Lemmas.Lasagna.CableBraid.Model.AnnulusTransfer

/-!
# Cabled homology along isotopies of tubes

If the end of an isotopy of the sphere carries one tube to another on the closed solid tori, it
carries the cables to cables, braid cobordisms to braid cobordisms and dotted annuli to dotted
annuli.  So its transports identify the cabled homologies of the two tubes, preserving the
bidegrees.

## Main results

* `Lasagna.Theory.transport_transport_symm`: a transport undoes that of the inverse.
* `Lasagna.CabledHomology.nonempty_gradedPiece_equiv_of_isotopic`: the pieces of the two tubes.
-/

open scoped Manifold ContDiff DirectSum Topology
open Metric Set

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)

/-- A transport undoes that of the inverse diffeomorphism. -/
theorem Theory.transport_transport_symm (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (hg hg') (K K' : SphereLink)
    (hK hK') (p : ℤ × ℤ) (x : A.space K' p) :
    A.transport g hg K K' hK p (A.transport g.symm hg' K' K hK' p x) = x := by
  have e : g.symm.trans g = Diffeomorph.refl (𝓡 3) S3 ∞ := by
    ext q : 1
    exact g.apply_symm_apply q
  have hr : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Diffeomorph.refl (𝓡 3) S3 ∞) := Manifold.Orientation.Preserves.id _
  have hKr : K'.IsMappedTo (Diffeomorph.refl (𝓡 3) S3 ∞) K' := by
    constructor <;> simp [tangentMap_id]
  rw [← A.transport_trans' g.symm g hg' hg (e ▸ hr) K' K K' hK' hK (e ▸ hKr) p x]
  convert A.transport_refl' hr K' hKr p x using 3

variable {m : ℕ} {L L' : Knot.Link (𝓡 3) S3 m} {T : Knot.Tube L} {T' : Knot.Tube L'}
  {Ξ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (α : Fin m → ℤ)

/-- The transports of the cables along `Ξ`. -/
private def cableTransport
    (hΞ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ)
    (hT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T' i (t, w))
    (q : Multiplicity α × (ℤ × ℤ)) :
    A.space (cable T q.1.1) q.2 ≃ₗ[R] A.space (cable T' q.1.1) q.2 :=
  A.transport Ξ hΞ _ _ (isMappedTo_cable hT q.1.1) q.2

/-- Equal homogeneous classes of one cable are equal in the sum of the cables. -/
private theorem of_pair {k : Multiplicity α} {p p' : ℤ × ℤ} {x : A.space (cable T k.1) p}
    {y : A.space (cable T k.1) p'}
    (h : DirectSum.of (fun d => A.space (cable T k.1) d) p x = DirectSum.of _ p' y) :
    DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (k, p) x =
      DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (k, p') y := by
  have e := congrArg (DirectSum.toModule R (ℤ × ℤ) (CableSum A T α)
    fun d => DirectSum.lof R (Multiplicity α × (ℤ × ℤ))
      (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (k, d)) h
  rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof,
    DirectSum.toModule_lof] at e
  exact e

variable {α}

/-- The relators of a carried tube are transports of relators. -/
private theorem cabledRelators_subset (hi : Manifold.IsSmoothlyIsotopicRefl Ξ)
    (hT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T' i (t, w)) :
    cabledRelators A T' α ⊆ (DirectSum.lmap fun q => (cableTransport A α
      (preserves_of_isotopicRefl hi) hT q).toLinearMap) '' cabledRelators A T α := by
  have hΞ := preserves_of_isotopicRefl hi
  obtain ⟨Φ, hΦo, hn, hΦ⟩ := exists_shellExtension hi
  have hball : Φ '' closedBall (0 : E4) 1 = closedBall 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) fun x hx =>
      ⟨Φ.symm x, ?_, Φ.apply_symm_apply x⟩
    · simpa [mem_closedBall_zero_iff, hn] using hx
    · rw [mem_closedBall_zero_iff, ← hn, Φ.apply_symm_apply]
      exact mem_closedBall_zero_iff.1 hx
  have hΦ1 : ∀ p : S3, Φ p = Ξ p := fun p => by simpa using hΦ p 1 (by norm_num)
  set f := DirectSum.lmap fun q => (cableTransport A α hΞ hT q).toLinearMap
  have hf : ∀ (q : Multiplicity α × (ℤ × ℤ)) (v : A.space (cable T q.1.1) q.2),
      f (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) q v) =
        DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T' q.1.1) q.2) q
          (cableTransport A α hΞ hT q v) := fun q v => by
    rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R]
    exact DirectSum.lmap_lof (fun q => (cableTransport A α hΞ hT q).toLinearMap) q v
  -- the values of carried annuli
  have hann : ∀ (k : Multiplicity α) (i : Fin m)
      (E' : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T' k.1)
        (cable T' (Lasagna.addPair k.1 i))) (_ : E'.IsDottedAnnulus T' i) (j : ℤ)
      (x : A.space roundUnknot (0, j)) (d : ℤ × ℤ) (v : A.space (cable T' k.1) d),
      letI := optionOrder Unit
      ∃ (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k.1)
          (cable T (Lasagna.addPair k.1 i))), E.IsDottedAnnulus T i ∧
        f (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2)
          (k.addPair i, E.surface.degree N fun b : Option Unit => b.elim (0, j) fun _ => d)
          (A.evaluate E (fun b : Option Unit => b.elim (0, j) fun _ => d) fun b => match b with
            | none => x
            | some () => (cableTransport A α hΞ hT (k, d)).symm v)) =
        DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T' q.1.1) q.2)
          (k.addPair i, E'.surface.degree N fun b : Option Unit => b.elim (0, j) fun _ => d)
          (A.evaluate E' (fun b : Option Unit => b.elim (0, j) fun _ => d) fun b => match b with
            | none => x
            | some () => v) := by
    intro k i E' hE j x d v
    let := optionOrder Unit
    obtain ⟨E, hE₀, hc⟩ := Diagram.IsDottedAnnulus.exists_carried hT hΞ hΦo hΦ hn hE
    refine ⟨E, hE₀, ?_⟩
    refine (hf _ _).trans (of_pair A α (k := k.addPair i) (Eq.symm ?_))
    refine (A.evaluate_natural' E E' Φ (Equiv.refl (Option Unit)) (dottedCarry Ξ) Ξ hc hΦo hball
      hΦ1 hΞ (isMappedTo_cable hT _) (fun b => b.elim (0, j) fun _ => d)
      (fun b => b.elim (0, j) fun _ => d)
      (fun b => match b with
        | none => x
        | some () => (cableTransport A α hΞ hT (k, d)).symm v)
      (fun b => match b with
        | none => x
        | some () => v) fun b => ?_).trans ?_
    · rcases b with _ | ⟨⟩
      · exact congrArg _ (A.transport_refl' _ _ _ _ x).symm
      · exact congrArg _ ((cableTransport A α hΞ hT (k, d)).apply_symm_apply v).symm
    · rw [koszulSign_refl, Units.val_one, one_smul]
      rfl
  rintro r (⟨k, b, E', d, v, hE, rfl⟩ | ⟨k, i, E', x, d, v, hx, hE, rfl⟩ |
    ⟨k, i, E', j, x, d, v, hj, hE, rfl⟩)
  · obtain ⟨E, hE₀, hc⟩ := hE.exists_carried hT hΞ hΦ hn
    refine ⟨_, Or.inl ⟨k, b, E, d, (cableTransport A α hΞ hT (k, d)).symm v, hE₀, rfl⟩, ?_⟩
    rw [map_sub, hf, hf, LinearEquiv.apply_symm_apply]
    refine congrArg (_ - ·) (of_pair A α (k := k) (Eq.symm ?_))
    refine (A.evaluate_natural' E E' Φ (Equiv.refl Unit) (fun _ => Ξ) Ξ hc hΦo hball hΦ1 hΞ
      (isMappedTo_cable hT k.1) (fun _ => d) (fun _ => d)
      (fun _ => (cableTransport A α hΞ hT (k, d)).symm v) (fun _ => v) fun _ => ?_).trans ?_
    · exact congrArg _ ((cableTransport A α hΞ hT (k, d)).apply_symm_apply v).symm
    · rw [koszulSign_of_subsingleton, Units.val_one, one_smul]
      rfl
  · obtain ⟨E, hE₀, e⟩ := hann k i E' hE _ x d v
    refine ⟨_, Or.inr (Or.inl ⟨k, i, E, x, d,
      (cableTransport A α hΞ hT (k, d)).symm v, hx, hE₀, rfl⟩), ?_⟩
    rw [map_sub, hf (k, d), LinearEquiv.apply_symm_apply]
    exact congrArg (_ - ·) e
  · obtain ⟨E, hE₀, e⟩ := hann k i E' hE j x d v
    exact ⟨_, Or.inr (Or.inr ⟨k, i, E, j, x, d,
      (cableTransport A α hΞ hT (k, d)).symm v, hj, hE₀, rfl⟩), e⟩

variable (α)

namespace CabledHomology

/-- **The cabled homology does not change along an isotopy of tubes.** -/
theorem nonempty_gradedPiece_equiv_of_isotopic (hi : Manifold.IsSmoothlyIsotopicRefl Ξ)
    (hT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T' i (t, w)) (p : ℤ × ℤ) :
    Nonempty (gradedPiece A T α p ≃ₗ[R] gradedPiece A T' α p) := by
  have hΞ := preserves_of_isotopicRefl hi
  have hT' : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ.symm (T' i (t, w)) = T i (t, w) :=
    fun i t w hw => by rw [← hT i t w hw, Ξ.symm_apply_apply]
  let f : CableSum A T α ≃ₗ[R] CableSum A T' α :=
    DirectSum.congrLinearEquiv (cableTransport A α hΞ hT)
  have hf : f.toLinearMap = DirectSum.lmap fun q => (cableTransport A α hΞ hT q).toLinearMap :=
    DirectSum.congrLinearEquiv_toLinearMap _
  have hrel : ⇑f.toLinearMap '' cabledRelators A T α = cabledRelators A T' α := by
    refine Subset.antisymm ?_ (hf ▸ cabledRelators_subset A hi hT)
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨r', hr', rfl⟩ := cabledRelators_subset A hi.symm hT' hr
    have e : f.toLinearMap.comp (DirectSum.lmap fun q => (cableTransport A α
        (preserves_of_isotopicRefl hi.symm) hT' q).toLinearMap) = LinearMap.id := by
      rw [hf, ← DirectSum.lmap_comp, ← DirectSum.lmap_id]
      refine congrArg _ (funext fun q => LinearMap.ext fun v => ?_)
      exact A.transport_transport_symm Ξ _ _ _ _ _ _ q.2 v
    exact (LinearMap.congr_fun e r').symm ▸ hr'
  have hspan : (Submodule.span R (cabledRelators A T α)).map f.toLinearMap =
      Submodule.span R (cabledRelators A T' α) := by rw [Submodule.map_span, hrel]
  let F : CabledHomology A T α ≃ₗ[R] CabledHomology A T' α :=
    Submodule.Quotient.equiv _ _ f hspan
  have hmk : ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (hk : ∀ i, (k.1 i : ℤ) - k.2 i = α i) (d : ℤ × ℤ)
      (v : A.space (cable T k) d),
      F (mk k hk d v) = mk k hk d (cableTransport A α hΞ hT (⟨k, hk⟩, d) v) := fun k hk d v => by
    refine congrArg Submodule.Quotient.mk ((LinearMap.congr_fun hf _).trans ?_)
    rw [← DirectSum.lof_eq_of R, DirectSum.lmap_lof]
    rfl
  refine ⟨F.ofSubmodules _ _ ?_⟩
  rw [gradedPiece, gradedPiece, Submodule.map_span]
  refine congrArg (Submodule.span R) (Subset.antisymm ?_ ?_)
  · rintro _ ⟨_, ⟨k, hk, d, v, hd, rfl⟩, rfl⟩
    exact ⟨k, hk, d, _, hd, hmk k hk d v⟩
  · rintro _ ⟨k, hk, d, v, hd, rfl⟩
    refine ⟨_, ⟨k, hk, d, (cableTransport A α hΞ hT (⟨k, hk⟩, d)).symm v, hd, rfl⟩, ?_⟩
    exact (hmk k hk d _).trans (by rw [LinearEquiv.apply_symm_apply])

end CabledHomology

end Lasagna

end
