import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.MapSlide

/-!
# The link map between the last two strata at the last vertex

The link map between the last two strata of a constructible bundle over the simplex has a value at
the last vertex.  The last edge of the bundle has the same value, and an extension of a bundle by a
framed map to its last fibre has this map as value.

## Main definitions

* `HigherFusion.FibredBundle.lastEdge m`: the last edge of the simplex.

## Main results

* `HigherFusion.FibredBundle.cornerMap_extend`, `HigherFusion.FibredBundle.cornerMap_lastEdge`
-/

open Set

noncomputable section

namespace HigherFusion.FibredBundle

open FramedFamily (PartialMap)
open ParameterSpace (cube)

variable {m : ℕ} {P : ParameterSpace} {D : Fin (m + 1 + 1) → FramedFamily P}

/-- The restriction to the last face is the one along the operator. -/
theorem reindex_castSucc (b : FibredBundle D) :
    b.reindex Fin.castSuccOrderEmb.toOrderHom = b.init := by
  have e (j : Fin (m + 1)) (x : (P.prod (cube j)).Points (D j.castSucc).dim) :
      ConstructibleBundle.unzipPoint Fin.castSuccOrderEmb.toOrderHom j x = x :=
    Prod.ext rfl (Prod.ext rfl (Region.unzipMap_id j x.2.2))
  refine ext_of_mem (fun j x => ?_) fun i j h x hx hi => ?_
  · exact ⟨fun h => (congrArg (· ∈ b.U j.castSucc) (e j x)).mp h.2,
      fun h => ⟨(b.mem_cubeSpace h).2, (congrArg (· ∈ b.U j.castSucc) (e j x)).mpr h⟩⟩
  · have H := b.reindex_of_mem Fin.castSuccOrderEmb.toOrderHom h hx hi
    exact ⟨H.1.trans (congrArg (b.link i.castSucc j.castSucc h) (e j x)),
      H.2.trans (congrArg (b.frame i.castSucc j.castSucc h) (e j x))⟩

/-- The last edge of the simplex. -/
def lastEdge (m : ℕ) : Fin (0 + 1 + 1) →o Fin (m + 1 + 1) where
  toFun := ![(Fin.last m).castSucc, Fin.last (m + 1)]
  monotone' := Fin.monotone_iff_le_succ.2 fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Fin.le_last _

variable (hE : (D (Fin.last _)).wall ⊆ (D (Fin.last _)).space)
  (hD : (D (Fin.last m).castSucc).wall ⊆ (D (Fin.last m).castSucc).space)

/-- The value at the last vertex of the link map between the last two strata of an extension. -/
theorem cornerMap_extend (b : FibredBundle fun j : Fin (m + 1) => D j.castSucc)
    (f : (D (Fin.last _)).PartialMap (D (Fin.last m).castSucc) univ) :
    cornerMap hE hD (extend b (.ofMap (constMap hE hD f))).top.lastMap = f := by
  have hi (s : P.Point) : (Region.onFace (P := P) (n := m) (s, 1)).2 ∈ Region.face m (m + 1) :=
    Region.onFace_mem.2 ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun h => absurd h (lt_irrefl _)⟩
  have e (s : P.Point) : TopStratum.before (Region.onFace (P := P) (n := m) (s, 1)) = (s, 1) :=
    Prod.ext rfl (Region.lower_onFace _)
  let g := constMap (b := b) hE hD f
  have hU (x : P.Points (D (Fin.last _)).dim) :
      (x.1, Region.onFace (P := P) (n := m) (x.2, 1)) ∈ (TopStratum.ofMap g).U ↔ x ∈ f.U := by
    refine (TopStratum.mem_ofMap g (i := Fin.last m)
      (x := (x.1, Region.onFace (P := P) (n := m) (x.2, 1))) (hi x.2)).trans ?_
    rw [e]
    exact and_iff_left_of_imp fun h => b.mem_vertex (f.mapsTo h)
  refine PartialMap.ext_of_mem (fun x => (mem_extend_last b _).trans (hU x)) fun x hx => ?_
  have hx' := (hU x).1 ((mem_extend_last b _).1 hx)
  have hb : (f.map x, x.2, 1) ∈ b.U (Fin.last m) := b.mem_vertex (f.mapsTo hx')
  have hg : ((x.1, x.2, 1) : (P.prod (cube m)).Points (D (Fin.last _)).dim) ∈ g.U := ⟨hx', hb⟩
  have h₁ := link_extend_last b (.ofMap g) (Fin.last m)
  have h₂ := TopStratum.mapLink_of_mem g (i := Fin.last m)
    (x := (x.1, Region.onFace (P := P) (n := m) (x.2, 1)))
      (by rwa [TopStratum.mapSet, mem_ofPred_eq, e]) (hi x.2)
  have h₃ : g.map (x.1, x.2, 1) = f.map x ∧ g.frame (x.1, x.2, 1) = f.frame x :=
    PartialMap.cut_of_mem _ _ _ _ _ hg
  have h₄ := b.refl (Fin.last m) _ hb
  rw [e, h₃.1, h₃.2, h₄.1] at h₂
  simp only [h₄.2, one_mul] at h₂
  exact ⟨(congrFun h₁.1 _).trans h₂.1, (congrFun h₁.2 _).trans (funext h₂.2)⟩

/-- The last edge has the same link map at the last vertex. -/
theorem cornerMap_lastEdge (b : FibredBundle D) :
    cornerMap (n := 0) hE hD (b.reindex (lastEdge m)).top.lastMap =
      cornerMap hE hD b.top.lastMap := by
  have e (x : P.Points (D (Fin.last _)).dim) :
      ConstructibleBundle.unzipPoint (lastEdge m) (Fin.last 1)
        ((x.1, Region.onFace (P := P) (n := 0) (x.2, 1)) : (P.prod (cube 1)).Points _) =
      (x.1, Region.onFace (P := P) (n := m) (x.2, 1)) := by
    refine Prod.ext rfl (Prod.ext rfl (funext fun k => ?_))
    have hk : (k : ℕ) ≤ m := Nat.lt_succ_iff.1 k.2
    have hu : Region.unzipMap (lastEdge m) (Fin.last 1) (0 : Fin 1 → ℝ) k =
        if m = (k : ℕ) then (0 : ℝ) else 1 := Fin.prod_univ_one (M := ℝ) _
    have h0 : (Region.onFace (P := P) (n := 0) (x.2, 1)).2 = 0 :=
      funext fun i => show (if h : (i : ℕ) < 0 then (1 : ℝ) else 0) = 0 from
        dif_neg (Nat.not_lt_zero _)
    refine Eq.trans (congrArg (fun u => Region.unzipMap (lastEdge m) (Fin.last 1) u k) h0)
      (hu.trans ?_)
    change _ = if h : (k : ℕ) < m then 1 else 0
    by_cases h : m = k
    · simp [← h]
    · simp [h, lt_of_le_of_ne hk (Ne.symm h)]
  have hi (s : P.Point) : (Region.onFace (P := P) (n := 0) (s, 1)).2 ∈ Region.face 0 1 :=
    Region.onFace_mem.2 ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun h => absurd h (lt_irrefl _)⟩
  have hU (x : P.Points (D (Fin.last _)).dim) :
      (x.1, Region.onFace (P := P) (n := 0) (x.2, 1)) ∈ b.reindexSet (lastEdge m) (Fin.last 1) ↔
        (x.1, Region.onFace (P := P) (n := m) (x.2, 1)) ∈ b.U (Fin.last (m + 1)) :=
    (and_iff_right (hi x.2).1).trans (iff_of_eq (congrArg (· ∈ b.U (Fin.last (m + 1))) (e x)))
  refine PartialMap.ext_of_mem hU fun x hx => ?_
  have H := b.reindex_of_mem (lastEdge m) (i := 0) (j := Fin.last 1) (Fin.zero_le _) hx (hi x.2)
  exact ⟨H.1.trans (congrArg (b.link (Fin.last m).castSucc (Fin.last (m + 1)) _) (e x)),
    H.2.trans (congrArg (b.frame (Fin.last m).castSucc (Fin.last (m + 1)) _) (e x))⟩

end HigherFusion.FibredBundle

end
