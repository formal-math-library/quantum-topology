/-
Copies of a surface of higher genus as copies of surfaces of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.MoveHoles
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartInverse
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.LateNeck

/-!
# Necks of higher genus and necks of genus two

A neck around a surface of genus `k + 1` is replaced by a covering in which the sheets are separate
at the time zero.  Copies of the surface become there copies of the surfaces of genus two in all the
sheets.

## Main results

* `FurtherProofs.PropertyP.BandedSurface.IsTrade.exists_number_eq`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The copies of a surface in a neck of a part. -/
theorem SurfaceNeck.forall₂_isImage_of_part {K : SurfaceNeck} {Z : Piece (Fin 2 → ℤˣ) pairTwist}
    {d : K.piece → Z} (hd : Piece.IsPart d) {Y : TwistedSpace} {f : Z → Y.toPiece}
    {d' : K.piece → Y.toPiece} (hd' : Piece.IsPart d') (h : ∀ x, f (d x) = d' x) (m : ℕ) :
    List.Forall₂ (Place.IsImage f)
      ((K.slab.map hd).places 0 (List.replicate m ⟨_, K.isAngle_slab.map hd⟩))
      (K.places hd' m) := by
  have h1 := Slab.forall₂_isImage_places (f := f) (S := K.slab.map hd) (S' := K.slab.map hd')
    (by
      show d' '' univ = f '' (d '' univ)
      rw [image_image, image_congr fun x _ => h x]) (by
      rintro _ ⟨x, -, rfl⟩
      rw [h]
      exact (hd'.injective.extend_apply _ _ x).trans (hd.injective.extend_apply _ _ x).symm)
    (ι := Unit) (E := fun _ => ⟨_, K.isAngle_slab.map hd⟩)
    (E' := fun _ => ⟨_, K.isAngle_slab.map hd'⟩) (by
      rintro - _ ⟨x, -, rfl⟩
      rw [h]
      exact (hd'.injective.extend_apply (fun x => K.plane x / ‖K.plane x‖) 0 x).trans
        (hd.injective.extend_apply (fun x => K.plane x / ‖K.plane x‖) 0 x).symm) 0
    (List.replicate m ())
  rwa [List.map_replicate, List.map_replicate] at h1

variable {n : Counting} (hn : IsInvariant n) (hv : VanishesOnTori n)
  {K : SurfaceNeck} {B : BandedSurface} {k : ℕ} [NeZero k]
  {G : B.piece isPlaneFun_one k → K.piece} {v : K → ℂ} (hK : K.IsModel B G v)

include hn hv hK

namespace BandedSurface

/-- **Copies of the surface in the neck** are copies in the slices near time zero of the other
covering. -/
theorem IsTrade.exists_number_eq {U : ℂ → ℂ} {hU : IsPlug U}
    {f : B.piece isPlaneFun_one k → B.piece hU.isPlaneFun k}
    (hf : ∀ x, 4 < |B.time isPlaneFun_one k x| →
      (B.base hU.isPlaneFun k (f x)).proj = (B.base isPlaneFun_one k x).proj ∧
      (B.base hU.isPlaneFun k (f x)).root = (B.base isPlaneFun_one k x).root)
    {X Y : TwistedSpace} (hX : X.IsConnected) (hY : Y.IsConnected) {κ : K.piece → X.toPiece}
    (hκ : Piece.IsPart κ) {κ' : B.piece hU.isPlaneFun k → Y.toPiece} {V : Opens X.toPiece}
    {hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V} {ι : X.toPiece.restrict V hV → Y.toPiece}
    (h : B.IsTrade hU.isPlaneFun n f (κ ∘ G) κ' ι) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ (l : List (Place (X.toPiece.restrict V hV))) l₁ l₂, IsSeparated l →
      List.Forall₂ (Place.IsImage (X := X.toPiece.restrict V hV) (Subtype.val : V → X.toPiece))
        l l₁ → List.Forall₂ (Place.IsImage ι) l l₂ → (∀ p ∈ l₁, Disjoint p.zeros (range κ)) →
      ∀ F : ((B.slab hU k).map h.isPart_piece).angles,
        (∀ y ∈ (B.slab hU k).region, ∃ r : ℝ, 0 < r ∧
          (B.base hU.isPlaneFun k y).proj.1 / (B.base hU.isPlaneFun k y).root = r * F.1 (κ' y)) →
        ∀ m, (n Y (((B.slab hU k).map h.isPart_piece).places 0 (List.replicate m F) ++ l₂) : ℚ) =
          c * n X (K.places hκ m ++ l₁) := by
  obtain ⟨σ, hσ, -, hσb⟩ := K.exists_subNeck (j := 1) (by norm_num)
  obtain ⟨e, he, he1⟩ := hK.exists_isLateNeck hf hσb
  obtain ⟨c, hc, h1⟩ := h.exists_number
  have hval : Piece.IsPart (X := X.toPiece.restrict V hV) (Subtype.val : V → X.toPiece) :=
    (Piece.isEmbedding_val V hV).isPart
  have hVσ (x : K.piece) : κ (σ x) ∈ V := by
    obtain ⟨x', h2, h3, -⟩ := he1 x
    rw [← SetLike.mem_coe, h.coe_eq, ← h3]
    rintro ⟨y, hy, hyx⟩
    rw [(hκ.comp hK.isPart).injective hyx] at hy
    exact h2.not_ge ((le_abs_self _).trans hy)
  have hW := (hκ.comp hσ).isPart_codRestrict V hV hVσ
  have hιe (x : K.piece) : ι ⟨κ (σ x), hVσ x⟩ = κ' (e x) := by
    obtain ⟨x', h2, h3, h4⟩ := he1 x
    have h5 : (κ ∘ G) x' = κ (σ x) := congrArg κ h3
    rw [← h4]
    exact (congrArg ι (Subtype.ext h5.symm)).trans (h.apply_eq x' (h5 ▸ hVσ x))
  have hk : Piece.IsPart (κ' ∘ e) := by
    have h2 : κ' ∘ e = ι ∘ fun x => (⟨κ (σ x), hVσ x⟩ : V) := funext fun x => (hιe x).symm
    rw [h2]
    exact h.isPart.comp hW
  refine ⟨c, hc, fun l l₁ l₂ hl hl₁ hl₂ hlκ F hF m => ?_⟩
  have hs₁ := (IsSeparated.of_isImage hval hl₁).1 hl
  have hs₂ := (IsSeparated.of_isImage h.isPart hl₂).1 hl
  -- the other insertions are off the covering
  have hlκ' : ∀ p ∈ l₂, Disjoint p.zeros (range κ') := fun p hp => disjoint_left.2
    ((Place.forall_zeros_iff hl₂ (P := (· ∉ range κ'))).2 (fun p hp x hx => by
      rintro ⟨y, hy⟩
      have h2 := (Place.forall_zeros_iff hl₁ (P := (· ∉ range κ))).1
        (fun p hp x hx => disjoint_left.1 (hlκ p hp) hx) p hp x hx
      have h3 : 4 < |B.time hU.isPlaneFun k y| := by
        have h3 : ι x ∈ range ι := ⟨x, rfl⟩
        rw [h.range_eq, ← hy] at h3
        exact not_le.1 fun h4 => h3 ⟨y, h4, rfl⟩
      obtain ⟨g, x', h4, rfl⟩ := exists_smul_eq hf h3
      have h5 : (κ ∘ G) x' ∈ V := by
        rw [← SetLike.mem_coe, h.coe_eq]
        rintro ⟨y, hy, hyx⟩
        rw [(hκ.comp hK.isPart).injective hyx, mem_ofPred, h4] at hy
        exact h3.not_ge hy
      let w : X.toPiece.restrict V hV := (⟨(κ ∘ G) x', h5⟩ : V)
      have h6 : ι (g • w) = ι x := (h.isPart.map_smul g w).trans
        ((congrArg (g • ·) (h.apply_eq x' h5)).trans ((h.isPart_piece.map_smul g _).symm.trans hy))
      exact h2 ⟨g • G x', (hκ.map_smul g _).trans (congrArg Subtype.val (h.isPart.injective h6))⟩)
        p hp)
  have h2 := List.rel_append (SurfaceNeck.forall₂_isImage_of_part
    (f := (Subtype.val : V → X.toPiece)) hW (hκ.comp hσ) (fun _ => rfl) m) hl₁
  have h3 := List.rel_append (SurfaceNeck.forall₂_isImage_of_part hW hk hιe m) hl₂
  rw [← he.number_places hn hv hY hK h.isPart_piece hk hF hs₂ hlκ',
    K.number_subNeck hn hX hκ hσ (by norm_num) hσb hs₁ hlκ]
  refine h1 _ _ _ ((IsSeparated.of_isImage hval h2).2
    (Slab.isSeparated_places hs₁ fun p hp x hx hxS _ => ?_)) h2 h3
  obtain ⟨y, -, rfl⟩ := hxS
  exact disjoint_left.1 (hlκ p hp) hx ⟨σ y, rfl⟩

end BandedSurface

end FurtherProofs.PropertyP
