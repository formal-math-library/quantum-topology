/-
The halves inside the necks of pieces with another filling.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.FilledPart

/-!
# Filled halves

A half of a piece is filled in another way: the other filling differs only before the neck and has
one torus end.

## Main definitions

* `FurtherProofs.PropertyP.TwistedHalf.IsFilling`: a half with another filling and one torus end.

## Main results

* `FurtherProofs.PropertyP.IsFilledPart.exists_isFilling`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Function Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {P W : Piece (Fin 2 → ℤˣ) pairTwist}

/-- A part of the new piece with one torus end is connected if the old part is. -/
theorem IsFilledPart.isPreconnected {s : P → ℍ[ℝ]} {w : W → ℍ[ℝ]} {O : Opens W}
    {hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O} {μ : W → P} {t : W → ℝ}
    {Φ : Fin 1 → TorusEnd W.frame (Fin 2 → ℤˣ)} {K : Set P} (h : IsFilledPart s w O hO μ t Φ K)
    {V : Set P} (hV : IsPreconnected V) (hKV : K ⊆ V) : IsPreconnected {x | x ∈ O → μ x ∈ V} := by
  set U : Set W := {x | x ∈ O → μ x ∈ V}
  have hE : IsPreconnected {x | 0 < t x} := by
    convert ((convex_Ioi (0 : ℝ)).prod (convex_univ (E := Fin 3 → ℝ))).isPreconnected.image
      (Φ 0).toFun ((Φ 0).contMDiffOn_toFun.continuousOn.mono fun p hp => hp.1) using 1
    ext x
    constructor
    · intro hx
      obtain ⟨k, y, hy⟩ := h.isTorusTime.exists_eq x hx
      exact ⟨(t x, y), ⟨hx, trivial⟩, Subsingleton.elim k 0 ▸ hy⟩
    · rintro ⟨⟨r, y⟩, ⟨hr, -⟩, rfl⟩
      exact (show (0 : ℝ) < r from hr).trans_eq (h.isTorusTime.height 0 r y hr).symm
  have hEU : {x | 0 < t x} ⊆ U := fun x hx hxO => hKV (h.mem_of_pos x hxO hx)
  have hμ {v : Set W} (hv : IsOpen v) : IsOpen (μ '' (O ∩ v)) := by
    convert (Piece.isPartOn_iff_isPart_restrict (hU := hO)).1 h.isPartOn
      |>.isOpenEmbedding.isOpenMap _ (hv.preimage continuous_subtype_val) using 1
    ext p
    exact ⟨fun ⟨x, hx, hxp⟩ => ⟨⟨x, hx.1⟩, hx.2, hxp⟩,
      fun ⟨x, hx, hxp⟩ => ⟨(show O from x).1, ⟨(show O from x).2, hx⟩, hxp⟩⟩
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hd => ?_
  wlog hEu : {x | 0 < t x} ⊆ u generalizing u v
  · refine (this v u hv hu (union_comm u v ▸ huv) (inter_comm u v ▸ hd) ?_).symm
    exact (isPreconnected_iff_subset_of_disjoint.1 hE u v hu hv (hEU.trans huv)
      (subset_empty_iff.1 (hd ▸ inter_subset_inter_left _ hEU))).resolve_left hEu
  have huv' {x} (hx : x ∈ U) (hxu : x ∈ u) (hxv : x ∈ v) : False :=
    hd.subset ⟨hx, hxu, hxv⟩
  -- the points in the new part
  have hK : ∀ x, (x ∈ O → μ x ∈ K) → x ∈ u := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := h.exists_joinedIn x 0 hx
    have h1 : range hxy.somePath ⊆ U :=
      range_subset_iff.2 fun r hxO => hKV (hxy.somePath_mem r hxO)
    rcases isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_range
      hxy.somePath.continuous) u v hu hv (h1.trans huv) (subset_empty_iff.1
        (hd ▸ inter_subset_inter_left _ h1)) with h2 | h2
    · exact h2 ⟨0, hxy.somePath.source⟩
    · exact (huv' (hEU hy) (hEu hy) (h2 ⟨1, hxy.somePath.target⟩)).elim
  left
  by_contra hUu
  obtain ⟨x₀, hx₀, hxu⟩ := not_subset.1 hUu
  have hx₀O : x₀ ∈ O := by
    by_contra h1
    exact hxu (hK x₀ fun h2 => (h1 h2).elim)
  obtain ⟨p, hpV, ⟨x, ⟨hxO, hxv⟩, rfl⟩, hp⟩ := hV (μ '' (O ∩ v)) (μ '' (O ∩ u) ∪ interior K) (hμ hv)
    ((hμ hu).union isOpen_interior) (fun p hp => by
      by_cases hpO : p ∈ μ '' O
      · obtain ⟨x, hxO, rfl⟩ := hpO
        exact (huv fun _ => hp).symm.imp (fun h1 => ⟨x, ⟨hxO, h1⟩, rfl⟩)
          fun h1 => .inl ⟨x, ⟨hxO, h1⟩, rfl⟩
      · exact .inr (.inr (h.compl_subset hpO))) ⟨μ x₀, hx₀ hx₀O, x₀,
        ⟨hx₀O, (huv hx₀).resolve_left hxu⟩, rfl⟩ (by
      obtain ⟨p, hp⟩ := h.nonempty
      refine ⟨p, hKV hp, ?_⟩
      by_cases hpO : p ∈ μ '' O
      · obtain ⟨x, hxO, rfl⟩ := hpO
        exact .inl ⟨x, ⟨hxO, hK x fun _ => hp⟩, rfl⟩
      · exact .inr (h.compl_subset hpO))
  rcases hp with ⟨y, ⟨hyO, hyu⟩, hy⟩ | hp
  · obtain rfl := h.isPartOn.injOn hyO hxO hy
    exact huv' (fun _ => hpV) hyu hxv
  · exact huv' (fun _ => hpV) (hK x fun _ => interior_subset hp) hxv

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- **A filled half**: the half `R'` is in the piece `W` where the half `R` is in the piece `P`.
The map `μ` identifies the part `O` of `W` with a part of `P`, which contains the neck.  The torus
end of `R'` is the end `Φ` of `W`, which has the time `t`. -/
structure TwistedHalf.IsFilling {R R' : TwistedHalf f A c} (s : P → ℍ[ℝ]) (w : W → ℍ[ℝ]) (O : Set W)
    (μ : W → P) (t : W → ℝ) (Φ : TorusEnd W.frame (Fin 2 → ℤˣ)) (τ : R.toPiece → P)
    (τ' : R'.toPiece → W) : Prop extends IsRefill s w τ τ' μ where
  card_eq : R'.card = 1
  isPreconnected : IsPreconnected (range τ')
  range_eq : range τ' = {x | x ∈ O → μ x ∈ range τ}
  neck_mem {r : ℝ} (y : N) : 0 < r → τ' (R'.neck (r, y)) ∈ O
  map_neck {r : ℝ} (y : N) : 0 < r → μ (τ' (R'.neck (r, y))) = τ (R.neck (r, y))
  exists_time : ∃ a, 0 ≤ a ∧ (∀ x, R'.time x = lateTime (t (τ' x) - a)) ∧
    ∀ k, (R'.ends k).length = Φ.length ∧
      ∀ r y, 0 < r → τ' ((R'.ends k).toFun (r, y)) = Φ.toFun (r + (a + 2), y)

theorem TwistedHalf.IsFilling.preconnectedSpace {R R' : TwistedHalf f A c} {s : P → ℍ[ℝ]}
    {w : W → ℍ[ℝ]} {O : Set W} {μ : W → P} {t : W → ℝ} {Φ : TorusEnd W.frame (Fin 2 → ℤˣ)}
    {τ : R.toPiece → P} {τ' : R'.toPiece → W} (h : IsFilling s w O μ t Φ τ τ') :
    PreconnectedSpace R'.toPiece :=
  ⟨h.isPart_new.isOpenEmbedding.isInducing.isPreconnected_image.1
    (image_univ.symm ▸ h.isPreconnected)⟩

/-- **A half gets another filling** if the other filling differs only before the neck. -/
theorem IsFilledPart.exists_isFilling [Nonempty N] {R : TwistedHalf f A c}
    [PreconnectedSpace R.toPiece] (hR : R.card = 0) {τ : R.toPiece → P} (hτ : Piece.IsPart τ)
    {s : P → ℍ[ℝ]} (hτs : Piece.CarriesField τ R.complexField s)
    (hτc : IsCompact (closure (range τ))) {w : W → ℍ[ℝ]} {O : Opens W}
    {hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O} {μ : W → P} {t : W → ℝ}
    {Φ : Fin 1 → TorusEnd W.frame (Fin 2 → ℤˣ)} {K : Set P}
    (h : IsFilledPart s w O hO μ t Φ K) (hK : K ⊆ τ '' {z | R.neckTime z ≤ 0}) :
    ∃ (R' : TwistedHalf f A c) (τ' : R'.toPiece → W),
      TwistedHalf.IsFilling (R := R.later 1) (R' := R') s w O μ t (Φ 0) τ τ' := by
  obtain ⟨R', τ', a, hn, h1, h2, ha, h3, h4, h5⟩ :=
    TwistedHalf.exists_isRefill_of_isFilledPart hR hτ hτs hτc h hK one_pos
  exact ⟨R', τ', { h1 with
    card_eq := hn
    isPreconnected := h2 ▸ h.isPreconnected (isPreconnected_range hτ.contMDiff.continuous)
      (hK.trans (image_subset_range _ _))
    range_eq := h2
    neck_mem := fun y hr => (h4 _ y hr).1
    map_neck := fun y hr => (h4 _ y hr).2
    exists_time := ⟨a, ha, h3, fun k => by
      obtain ⟨l, hl⟩ := h5 k
      exact Subsingleton.elim l 0 ▸ hl⟩ }⟩

end FurtherProofs.PropertyP
