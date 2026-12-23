import Canon.Lemmas.FurtherNotions.SingularManifold.LinkCollar
import Canon.Lemmas.FurtherNotions.SingularManifold.NestedWalls

/-!
# The corners of the cut-open strata

Where two walls of a cut-open stratum meet, the identification of the one with the pulled back links
is given by that of the other and by the wall inside the links.

## Main results

* `ConeMaps.CollarSystem.IsBody.isNested`: the walls of the cut-open strata fit together.
-/

open Bundle HigherBord Set Function

open scoped ContDiff Manifold Topology

namespace CobordismSingularities

variable {n k : ℕ} {X : StructuredSingularityDatum n k}

/-- Inside a link the value at a vector over a wall is that of the inner link at the value of the
vector beneath. -/
theorem StructuredSingularityDatum.mem_link_of_mem_linkWall {i : Fin k} {i' : Fin (i : ℕ)}
    {j : Fin ((i' : ℕ) + 1)} {e e' p : PointVector} {b b' : ℝ} {c : (X.bundle i.succ).Total}
    {y : (X.bundle (i'.castLE i.isLt.le).succ).Total}
    {z : (X.bundle (linkCodim (i := i'.castLE i.isLt.le) j)).Total}
    (h : ((e, (b, c)), y) ∈ X.link i i'.succ)
    (h' : ((e', (b', y)), z) ∈ X.link (i'.castLE i.isLt.le) j)
    (hw : (((c.proj, e), e'), p) ∈ X.linkWall i i' j) :
    (((p.1, Pi.single (radialCoord i i') b' + p.2), (b, c)), z) ∈
      X.link i (j.castLE (Nat.succ_le_succ i'.isLt.le)) := by
  obtain ⟨U, ε, -, hx, hε, H⟩ := X.exists_forall_mem_link_iff i c.proj
  exact (H i' j (p.1, Pi.single (radialCoord i i') b' + p.2) b c z hx
    ((of_mem_linkWall (zero_mem_linkWall hw)).1.trans_lt hε)).2
    ⟨e, e', p, y, 0, b', h, h', hw, le_rfl, Prod.ext (by rw [Pi.single_zero, zero_add]) rfl⟩

variable {M : Type} [TopologicalSpace M] {S : ConeMaps X M}

namespace ConeMaps.CollarSystem

variable {C : S.CollarSystem} {β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ} {r : ℕ}

/-- The walls of the cut-open strata fit together: in the corner of two walls the vectors of a
stratum are on the cones over the deeper one of the two strata beneath. -/
theorem IsBody.isNested (hS : S.IsSingularManifold) (B : C.IsBody r β) {i : Fin k}
    {i' : Fin (i : ℕ)} {j : Fin ((i' : ℕ) + 1)} :
    X.toStructuredShape.IsNested i i' j (fun _ => C.a) (C.graph β r i.succ)
      (C.wallGraph β r (i := i) (j := linkCodim (j.castLE (Nat.succ_le_succ i'.isLt.le)))
        ((Nat.lt_succ_iff.1 j.isLt).trans i'.isLt.le))
      (C.wallGraph β r (i := i) (j := linkCodim i'.succ) (Nat.lt_succ_iff.1 i'.succ.isLt))
      (C.wallGraph β r (i := i'.castLE i.isLt.le) (j := linkCodim (i := i'.castLE i.isLt.le) j)
        (Nat.lt_succ_iff.1 j.isLt)) := by
  rintro zS ⟨v, hv, rfl⟩ ⟨⟨e, b₁, c⟩, yE⟩ hE y e' p p' a₁ a' b b' h0 ha h0' ha' heS hW hW' hL
  obtain ⟨v₁, q, w, -, hq, ⟨⟨hqe, hwp⟩, hwz⟩, hg⟩ := hW
  obtain rfl : v = v₁ := B.injective_cut _
    (Prod.ext (congrArg (fun g => g.1.1.1.1) hg) (congrArg (fun g => g.1.1.2.1) hg))
  obtain rfl : e = q := congrArg (fun g => g.1.2) hg
  obtain rfl : y = C.cut β r _ w := congrArg (fun g => g.2) hg
  obtain ⟨v', q', w', -, hq', ⟨⟨hqe', hwp'⟩, hwz'⟩, hg'⟩ := hW'
  obtain rfl : e' = q' := congrArg (fun g => g.1.2) hg'
  obtain rfl : p = C.cut β r _ w' := congrArg (fun g => g.2) hg'
  have hcut : C.cut β r _ v' = (Pi.single (radialCoord k i) a₁ + (C.cut β r _ w).1,
      Pi.single (radialCoord k i) b + (C.cut β r _ w).2) :=
    (Prod.ext (congrArg (fun g => g.1.1.1.1) hg') (congrArg (fun g => g.1.1.2.1) hg')).symm
  obtain rfl : b₁ = b := congrArg Prod.fst heS
  obtain rfl : c = S.frame i.succ v := congrArg Prod.snd heS
  have hpos := C.pos
  have hsq : 0 < squeeze C.a a₁ := by linarith [half_le_squeeze (a := C.a) h0]
  have hsq' : 0 < squeeze C.a a' := by linarith [half_le_squeeze (a := C.a) h0']
  -- the vector of the stratum `i' + 1`
  have hx := C.offWalls_mem_openLinkPoints _ (fun p hp => nonneg_of_mem_linkVectors hq hp) hqe
  obtain ⟨w₁, hw₁, hz₁⟩ := C.exists_cone_vector _ hS hx (half_pos hpos) (half_lt_self hpos) hsq
    (squeeze_lt ha) hwp (v := v.2) hwz b₁
  obtain rfl : w₁ = v' := B.injective_cut _
    ((B.cut_cone_eq_add _ hS hx h0 ha hwp hw₁ hwz hz₁).trans hcut.symm)
  -- the vector of the stratum `j`
  have hx' := C.offWalls_mem_openLinkPoints _ (fun p hp => nonneg_of_mem_linkVectors hq' hp) hqe'
  obtain ⟨w₂, hw₂, hz₂⟩ := C.exists_cone_vector _ hS hx' (half_pos hpos) (half_lt_self hpos) hsq'
    (squeeze_lt ha') hwp' hwz' b'
  have hcut₂ := B.cut_cone_eq_add _ hS hx' h0' ha' hwp' hw₂ hwz' hz₂
  -- it is on the cone over the stratum `i + 1`
  have hL0 := StructuredSingularityDatum.zero_mem_linkWall hL
  have hp0 := (StructuredSingularityDatum.of_mem_linkWall hL0).1
  have hz : (((Pi.single (radialCoord i i') a' + p'.1, Pi.single (radialCoord i i') b' + p'.2),
      (b₁, S.frame i.succ v)), S.frame _ w₂) ∈
        X.link i (j.castLE (Nat.succ_le_succ i'.isLt.le)) := by
    rw [← update_eq_single_add hp0]
    exact C.link_update i (j.castLE (Nat.succ_le_succ i'.isLt.le)) v.1 _ _ b₁ v.2 _
      (X.mem_link_of_mem_linkWall (y := S.frame _ w₁)
        ((C.offWalls_mem_link _ (fun p hp => nonneg_of_mem_linkVectors hq hp)).1 hz₁)
        ((C.offWalls_mem_link _ (fun p hp => nonneg_of_mem_linkVectors hq' hp)).1 hz₂) hL)
      i' (Nat.lt_succ_iff.1 j.isLt) ((congrArg (· < 4 * C.a) hp0).mpr (by linarith)) a' h0'
      (by linarith)
  obtain ⟨h1, h2, e₂⟩ := C.cone_linkWall hS (s := v.1) (S.proj_frame v.1 v.2 ▸ hL0)
    (r := squeeze C.a a₁) (t := a') hsq (by linarith [squeeze_lt ha]) h0' ha' hqe hw₁
  have hj : (linkCodim (j.castLE (Nat.succ_le_succ i'.isLt.le)) : ℕ) ≤ i :=
    (Nat.lt_succ_iff.1 j.isLt).trans i'.isLt.le
  have hq₃ : (S.label v.1, ((Pi.single (radialCoord i i') a' + p'.1 : ℕ → ℝ),
      (Pi.single (radialCoord i i') b' + p'.2 : ℕ → ℝ))) ∈ X.toStructuredShape.linkVectors i
        (j.castLE (Nat.succ_le_succ i'.isLt.le)) :=
    ⟨_, hz, Prod.ext (S.proj_frame v.1 v.2) rfl⟩
  have hn : ∀ q < (i : ℕ) - j, 0 ≤ (Pi.single (radialCoord i i') a' + p'.1 : ℕ → ℝ) q :=
    fun q hq => nonneg_of_mem_linkVectors hq₃ hq
  have hz' := (C.offWalls_mem_link hj hn).2 hz
  have hx₃ := C.offWalls_mem_openLinkPoints hj hn h2
  obtain ⟨w₃, hw₃, hz₃⟩ := C.exists_cone_vector hj hS hx₃ hsq (squeeze_lt ha) (half_pos hpos)
    (half_lt_self hpos) (hw₂.trans e₂) hz' 0
  have e₃ := hcut₂.symm.trans (B.cut_cone_eq_add hj hS hx₃ h0 ha hw₃ (hw₂.trans e₂) hz₃ hz')
  exact ⟨v, _, w₃, hv, hq₃, ⟨⟨h2, hw₃⟩, hz₃⟩, Prod.ext rfl (Prod.ext
    (sub_eq_iff_eq_add'.2 (congrArg Prod.fst e₃)) (sub_eq_iff_eq_add'.2 (congrArg Prod.snd e₃)))⟩

end ConeMaps.CollarSystem

end CobordismSingularities
