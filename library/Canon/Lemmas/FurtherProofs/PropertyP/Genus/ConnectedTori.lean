/-
A space in which tori are exchanged is connected.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.RootCovering
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusExcision
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ConnectedUnion

/-!
# Exchange of tori in connected spaces

Every component of a covering of the plane without finitely many points reaches far out.  So a
connected space in which neighbourhoods of tori are replaced by the product of a torus and such a
covering is connected.

## Main results

* `FurtherProofs.PropertyP.torusHalf_eq_univ_of_isClopen`: the components of the product.
* `FurtherProofs.PropertyP.TwistedHalf.IsComplement.isConnected_torusHalf`: the exchange.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

open PuncturedPlane

variable {k : ℕ} {Z : PuncturedPlane k} {n : Fin 2 → ℤ}

/-- The plane without the zeros is connected. -/
theorem PuncturedPlane.isPreconnected_ne_zero (Z : PuncturedPlane k) :
    IsPreconnected {z | Z.toFun z ≠ 0} := by
  have h1 : {z | Z.toFun z ≠ 0} = (range Z.zero)ᶜ := by
    ext z
    refine ⟨?_, fun h h' => ?_⟩
    · rintro h ⟨l, rfl⟩
      have h1 := Z.apply_eq l 0 (by simpa using Z.radius_pos)
      rw [mul_zero, add_zero, map_zero] at h1
      exact h h1
    · obtain ⟨l, w, hw, rfl⟩ := Z.exists_eq z (by simpa [h'] using Z.radius_pos)
      rw [Z.apply_eq l w hw, map_eq_zero] at h'
      exact h ⟨l, by simp [h']⟩
  rw [h1]
  exact ((finite_range _).countable.isPathConnected_compl_of_one_lt_rank
    (by simp [Complex.rank_real_complex])).isConnected.isPreconnected

variable [NeZero k]

theorem exists_lt_outerTime (r : ℝ) : ∃ z, 3 ≤ ‖z‖ ∧ r < outerTime z := by
  refine ⟨outerPoint (max r 0 + 1 : ℝ), norm_outerPoint_ge ?_, ?_⟩
  · rw [Complex.ofReal_re]
    positivity
  · rw [outerTime_outerPoint, Complex.ofReal_re, lateTime_of_ge (by linarith [le_max_right r 0])]
    linarith [le_max_left r 0]

/-- Every component of the covering meets the ends far out. -/
theorem eq_univ_of_isClopen {S : Set (RootSpace k Z.toFun)} (hS : IsClopen S) {r : ℝ}
    (h : ∀ p : RootSpace k Z.toFun, r < outerTime p.proj → p ∈ S) : S = univ := by
  have hp : IsOpenMap (RootSpace.proj : RootSpace k Z.toFun → ℂ) :=
    RootSpace.isLocalHomeomorph_proj.isOpenMap
  have h1 : {p : RootSpace k Z.toFun | p.proj ∈ RootSpace.proj '' Sᶜ} =
      ⋃ ζ : rootsOfUnity k ℂ, (fun p => ζ • p) ⁻¹' Sᶜ := by
    ext p
    rw [mem_iUnion]
    refine ⟨fun ⟨q, hq, hqp⟩ => ?_, fun ⟨ζ, hζ⟩ => ⟨_, hζ, rfl⟩⟩
    obtain ⟨ζ, rfl⟩ := RootSpace.exists_smul_eq hqp
    exact ⟨ζ, hq⟩
  have h2 : IsClosed {p : RootSpace k Z.toFun | p.proj ∈ RootSpace.proj '' Sᶜ} := by
    rw [h1]
    exact isClosed_iUnion_of_finite fun ζ =>
      hS.isOpen.isClosed_compl.preimage (RootSpace.continuous_smul ζ)
  by_contra hne
  obtain ⟨p, hpS⟩ := (ne_univ_iff_exists_notMem _).1 hne
  obtain ⟨z, hz, hz'⟩ := exists_lt_outerTime r
  have h3 : Z.toFun z ≠ 0 := by
    rw [← Z.outerRoot_pow z hz]
    exact pow_ne_zero _ (Z.outerRoot_ne_zero hz)
  have h4 (w) (hw : Z.toFun w ≠ 0) : ∃ q : RootSpace k Z.toFun, q.proj = w := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (Z.toFun w) (NeZero.pos k)
    exact ⟨.mk w y (fun h => hw (by rw [← hy, h, zero_pow (NeZero.ne k)])) hy.symm, rfl⟩
  obtain ⟨q₀, hq₀⟩ := h4 z h3
  obtain ⟨w, -, ⟨q, hq, rfl⟩, ⟨q', hq', hqq'⟩⟩ := Z.isPreconnected_ne_zero (RootSpace.proj '' Sᶜ)
    (RootSpace.proj '' {p : RootSpace k Z.toFun | p.proj ∈ RootSpace.proj '' Sᶜ}ᶜ)
    (hp _ hS.isClosed.isOpen_compl) (hp _ h2.isOpen_compl) (fun w hw => by
      obtain ⟨q, rfl⟩ := h4 w hw
      exact (em (q.proj ∈ RootSpace.proj '' Sᶜ)).imp_right fun h => ⟨q, h, rfl⟩)
    ⟨p.proj, Z.toFun_proj_ne_zero p, mem_image_of_mem _ hpS⟩
    ⟨z, h3, q₀, fun ⟨q, hq, hqq⟩ => hq (h q (by rwa [hqq, hq₀])), hq₀⟩
  exact hq' ⟨q, hq, hqq'.symm⟩

/-- Every component of the half meets the neck. -/
theorem torusHalf_eq_univ_of_isClopen {W : Set (torusHalf Z n).toPiece} (hW : IsClopen W) {r : ℝ}
    (h : ∀ x, r < (torusHalf Z n).neckTime x → x ∈ W) : W = univ := by
  have h0 : Continuous (torusPiece.mk n Z.isLocalFrameOn_frame) :=
    (torusPiece.isLocalDiffeomorph_mk n Z.isLocalFrameOn_frame).contMDiff.continuous
  have h1 : {p : RootSpace k Z.toFun | torusPiece.mk n Z.isLocalFrameOn_frame (p, 0) ∈ W} = univ :=
    eq_univ_of_isClopen (r := r) (hW.preimage (h0.comp (by fun_prop))) fun p hp => h _ <| by
      show r < outerTime (torusBase n Z.isLocalFrameOn_frame _).1.proj
      rwa [torusPiece.base_mk]
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨⟨p, s⟩, rfl⟩ := torusPiece.exists_mk_eq n Z.isLocalFrameOn_frame x
  have h2 := hW.preimage (f := fun s => torusPiece.mk n Z.isLocalFrameOn_frame (p, s))
    (h0.comp (by fun_prop))
  exact (isClopen_iff.1 h2).elim (fun h3 => (h3.subset (h1.superset (mem_univ p))).elim)
    fun h3 => h3.superset (mem_univ s)

/-! ### The sheets -/

/-- The sheet of a point of the product of a torus and copies of the plane. -/
def sheetIndex (n : Fin 2 → ℤ) (x : (torusHalf (.whole k) n).toPiece) : rootsOfUnity k ℂ :=
  let p := (torusBase n (whole k).isLocalFrameOn_frame x).1
  ⟨Units.mk0 p.root p.root_ne_zero, (mem_rootsOfUnity' k _).2 p.root_pow⟩

theorem sheetIndex_smul (g : Fin 2 → ℤˣ) (x : (torusHalf (.whole k) n).toPiece) :
    sheetIndex n (g • x) = sheetIndex n x :=
  Subtype.ext (Units.ext (congrArg (fun p => p.1.root) (RootData.base_smul g x)))

theorem isOpen_sheetIndex (S : Set (rootsOfUnity k ℂ)) :
    IsOpen {x : (torusHalf (.whole k) n).toPiece | sheetIndex n x ∈ S} := by
  have h1 : Continuous fun x : (torusHalf (.whole k) n).toPiece =>
      (torusBase n (whole k).isLocalFrameOn_frame x).1.root :=
    RootSpace.continuous_root.comp (continuous_fst.comp RootData.contMDiff_base.continuous)
  have h2 : {x : (torusHalf (.whole k) n).toPiece | sheetIndex n x ∈ S}ᶜ =
      ⋃ ζ : (Sᶜ : Set (rootsOfUnity k ℂ)), {x : (torusHalf (.whole k) n).toPiece |
        (torusBase n (whole k).isLocalFrameOn_frame x).1.root = ((ζ.1 : ℂˣ) : ℂ)} := by
    ext x
    rw [mem_iUnion]
    refine ⟨fun hx => ⟨⟨_, hx⟩, rfl⟩, fun ⟨ζ, hζ⟩ hx => ζ.2 ?_⟩
    rwa [show ζ.1 = sheetIndex n x from Subtype.ext (Units.ext hζ.symm)]
  rw [← isClosed_compl_iff, h2]
  exact isClosed_iUnion_of_finite fun ζ => isClosed_eq h1 continuous_const

theorem sheetIndex_neck (ζ : rootsOfUnity k ℂ) {t : ℝ} (ht : 0 < t) (x : Fin 3 → ℝ) :
    sheetIndex n ((torusHalf (.whole k) n).neck (t, slicePoint ζ x)) = ζ :=
  Subtype.ext (Units.ext ((torusBase_torusHalf_neck (whole k) n ζ ht x).2.1.trans (mul_one _)))

/-! ### Unions -/

variable {L : TwistedHalf (slicesFrame k) (slicesTurn n) fun _ => unitI} {X X' : TwistedSpace}
  {l : L.toPiece → X.toPiece} {φ : (torusHalf (.whole k) n).toPiece → X.toPiece}
  {i : OpenPartialHomeomorph L.toPiece X'} {j : OpenPartialHomeomorph (torusHalf Z n).toPiece X'}
  {T : ℝ}

/-- **The exchange of tori** in a connected space gives a connected space. -/
theorem TwistedHalf.IsComplement.isConnected_torusHalf (hL : L.IsComplement l φ)
    (hφ : Piece.IsPart φ) (h : L.IsUnion (torusHalf Z n) X' i j T) (hX : X.IsConnected) :
    X'.IsConnected := by
  refine hL.isConnected rfl hφ h (fun V hV hVg => ⟨{x | slicePoint (sheetIndex n x) 0 ∈ V},
    ⟨isOpen_compl_iff.1 (isOpen_sheetIndex {ζ | slicePoint ζ 0 ∈ V}ᶜ),
      isOpen_sheetIndex {ζ | slicePoint ζ 0 ∈ V}⟩, fun g x hx => ?_, fun t y ht => ?_⟩)
    (fun S hS => torusHalf_eq_univ_of_isClopen hS) hX
  · exact (congrArg (fun ζ => slicePoint ζ 0 ∈ V) (sheetIndex_smul g x)).mpr hx
  · obtain ⟨ζ, x, rfl⟩ := isTorusUnion_slicePoint.exists_eq y
    refine (iff_of_eq (congrArg (fun ζ => slicePoint ζ 0 ∈ V) (sheetIndex_neck ζ ht x))).trans ?_
    rcases isClopen_iff.1 (hV.preimage
      (isTorusUnion_slicePoint.isLocalDiffeomorph ζ).contMDiff.continuous) with h1 | h1
    · exact iff_of_false (fun h2 => h1.subset h2) fun h2 => h1.subset h2
    · exact iff_of_true (h1.superset (mem_univ 0)) (h1.superset (mem_univ x))

end FurtherProofs.PropertyP
