/-
The cohomology of families of surfaces relative to all outgoing boundaries.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.FibreCohomology
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OutgoingCocycles
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Unions
import Canon.Lemmas.StatementNotions.OpenModuli.DetSystem
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.PairBases
import Canon.FurtherNotions.OpenClosedModuli.OutgoingLine

/-!
# Cohomology relative to the outgoing boundaries

The total space of a family of surfaces with all its outgoing collars is a pair of spaces.  If the
surfaces consist of two pieces, this pair is glued from those of the pieces, and its cohomology does
not change under pullback.

## Main results

* `FurtherNotions.OpenClosedModuli.isQuis_total`, `bijective_total`: pullbacks.
* `FurtherNotions.OpenClosedModuli.nonempty_res_outgoingEnds`: the cohomology is finite.
* `FurtherNotions.OpenClosedModuli.isPairGluing_composite`, `isPairGluing_union`
-/

open AlgebraicTopology CategoryTheory ChainFactorization Function Module Set Topology
  StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {L : Type u} {α α' β β' γ : OpenClosedBoundary L} {m n : ℕ}

/-- An outgoing collar in the total space. -/
def endMap (X : OpenClosedFamily α β n) (k : Fin β.numClosed ⊕ Fin β.numOpen) :
    C(ExtendedSimplex n × collar k, ExtendedSimplex n × X.carrier) :=
  totalMap (X.isCollar_outgoing k).1

theorem isOpenEmbedding_endMap (X : OpenClosedFamily α β n)
    (k : Fin β.numClosed ⊕ Fin β.numOpen) : IsOpenEmbedding (endMap X k) :=
  isOpenEmbedding_totalMap _

theorem endMap_ne (X : OpenClosedFamily α β n) (k l : Fin β.numClosed ⊕ Fin β.numOpen) (hkl : k ≠ l)
    (p : ExtendedSimplex n × collar k) (q : ExtendedSimplex n × collar l) :
    endMap X k p ≠ endMap X l q := fun h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  rw [h₁] at h₂
  exact X.outgoing_ne k l hkl _ _ _ h₂

theorem mem_outgoingEnds {X : OpenClosedFamily α β n} {q : ExtendedSimplex n × X.carrier} :
    q ∈ outgoingEnds X ↔ ∃ k p, endMap X k p = q :=
  ⟨fun ⟨k, z, h⟩ => ⟨k, (q.1, z), Prod.ext rfl h⟩, fun ⟨k, p, h⟩ => ⟨k, p.2, h ▸ rfl⟩⟩

theorem isOpen_outgoingEnds (X : OpenClosedFamily α β n) : IsOpen (outgoingEnds X) := by
  have h : outgoingEnds X = ⋃ k, range (endMap X k) := ext fun q => by
    rw [mem_outgoingEnds, mem_iUnion]
    rfl
  rw [h]
  exact isOpen_iUnion fun k => (isOpenEmbedding_endMap X k).isOpen_range

section Pullback

/-- The cohomology of a family is that of its members. -/
theorem isQuis_fibre (X : OpenClosedFamily α β n) (b : ExtendedSimplex n) :
    (relRestrict (fibreMap b) (fun _ h => h : MapsTo (fibreMap b) {x | (b, x) ∈ outgoingEnds X}
      (outgoingEnds X))).IsQuis :=
  isQuis_relRestrict_fibre (isOpenEmbedding_endMap X) (fun _ _ => rfl) (endMap_ne X) b
    (fun _ => mem_outgoingEnds) (fun _ => Iff.rfl) _

theorem mem_outgoingEnds_iff {X Y : OpenClosedFamily α β n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : X.IsIso Y φ)
    (q : ExtendedSimplex n × X.carrier) :
    q ∈ outgoingEnds X ↔ totalMap h.isEmbeddingFamily q ∈ outgoingEnds Y :=
  exists_congr fun k => exists_congr fun z => by
    rw [totalMap_apply, ← h.outgoing, (h.isEmbeddingFamily.injective q.1).eq_iff]

variable {X Y : ModuliSimplex α β}

theorem mapsTo_outgoingEnds (f : X ⟶ Y) :
    MapsTo (ModuliSimplex.total f) (outgoingEnds X.2) (outgoingEnds Y.2) :=
  fun q => (mem_outgoingEnds_iff f.2 q).1

/-- The cohomology relative to the outgoing boundaries does not change under maps of simplices. -/
theorem isQuis_total (f : X ⟶ Y) :
    (relRestrict (ModuliSimplex.total f) (mapsTo_outgoingEnds f)).IsQuis := by
  have hm : MapsTo (Y.2.comapMap f.1.1) (outgoingEnds (Y.2.comap f.1.1)) (outgoingEnds Y.2) :=
    fun _ h => h
  have h : (relRestrict (Y.2.comapMap f.1.1) hm).IsQuis := by
    let b : ExtendedSimplex X.1 := Classical.arbitrary _
    exact isQuis_of_comp (ψ := relRestrict (fibreMap b)
      (fun _ h => h : MapsTo (fibreMap b) {x | (b, x) ∈ outgoingEnds (Y.2.comap f.1.1)}
        (outgoingEnds (Y.2.comap f.1.1))))
      (isQuis_fibre Y.2 (ExtendedSimplex.map f.1.1 b)) (isQuis_fibre (Y.2.comap f.1.1) b)
  exact h.comp (isQuis_relRestrict (isOpenEmbedding_totalMap _) f.2.surjective_totalMap
    (mem_outgoingEnds_iff f.2))

theorem bijective_total (f : X ⟶ Y) : ∀ i < 2, Bijective
    (relativeCohomology.map ℤ ℤ i (ModuliSimplex.total f) (mapsTo_outgoingEnds f)) :=
  bijective_map_of_isQuis (isQuis_total f)

end Pullback

section Finiteness

instance {c o : ℕ} (k : Fin c ⊕ Fin o) : PathConnectedSpace (collar k) := by
  rcases k with k | k
  · have h : PathConnectedSpace annulus := by
      let f : Ioo (1 : ℝ) 8 × ℝ → annulus := fun p => ⟨p.1.1 * Complex.exp (p.2 * Complex.I), by
        have h : ‖(p.1.1 : ℂ) * Complex.exp (p.2 * Complex.I)‖ = p.1.1 := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (zero_le_one.trans p.1.2.1.le)]
        exact ⟨lt_of_lt_of_eq p.1.2.1 h.symm, lt_of_eq_of_lt h p.1.2.2⟩⟩
      have hf : Surjective f := fun z =>
        ⟨(⟨‖z.1‖, z.2⟩, Complex.arg z.1), Subtype.ext (Complex.norm_mul_exp_arg_mul_I z.1)⟩
      have : PathConnectedSpace (Ioo (1 : ℝ) 8) := isPathConnected_iff_pathConnectedSpace.1
        ((convex_Ioo 1 8).isPathConnected ⟨2, by norm_num, by norm_num⟩)
      exact hf.pathConnectedSpace (by fun_prop)
    exact (collarAnnulus k).symm.surjective.pathConnectedSpace (collarAnnulus k).symm.continuous
  · exact inferInstanceAs (PathConnectedSpace halfAnnulus)

/-- The cohomology relative to the outgoing boundaries has a free resolution. -/
theorem nonempty_res_outgoingEnds (X : OpenClosedFamily α β n) :
    Nonempty (DetCohomology.Res (relCoboundary (outgoingEnds X))) := by
  have b : ExtendedSimplex n := Classical.arbitrary _
  obtain ⟨h0, h1⟩ := X.finite_relCohomology_of_joinedIn (A := {x | (b, x) ∈ outgoingEnds X})
    (finite_range fun k => X.outgoing k b (Classical.arbitrary (collar k))) (by
      rintro x ⟨k, z, hz⟩
      obtain rfl : X.outgoing k b z = x := hz
      refine ⟨_, ⟨k, rfl⟩, ((isPathConnected_range
        ((X.isCollar_outgoing k).1.isOpenEmbedding b).continuous).joinedIn _ ⟨z, rfl⟩ _
          ⟨_, rfl⟩).mono ?_⟩
      rintro _ ⟨w, rfl⟩
      exact ⟨k, w, rfl⟩)
  have : IsAddTorsionFree (relFunctions {x | (b, x) ∈ outgoingEnds X}) :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.1 inferInstance
  obtain ⟨a⟩ := nonempty_res_of_finite (d := relCoboundary {x | (b, x) ∈ outgoingEnds X})
  exact ⟨(DetCohomology.exists_push_eq (isQuis_fibre X b) a).choose⟩

theorem exists_bases_outgoingEnds (X : OpenClosedFamily α β n) : ∃ k l,
    Nonempty (Basis (Fin k) ℤ (relativeCohomology ℤ _ ℤ (outgoingEnds X) 0)) ∧
      Nonempty (Basis (Fin l) ℤ (relativeCohomology ℤ _ ℤ (outgoingEnds X) 1)) :=
  exists_bases (nonempty_res_outgoingEnds X).some

end Finiteness

section Gluing

open FurtherNotions

theorem mk_mem_outgoingEnds_iff {X : OpenClosedFamily α β n} {b : ExtendedSimplex n}
    {x : X.carrier} : (b, x) ∈ outgoingEnds X ↔ ∃ p, X.outPoint b p = x :=
  ⟨fun ⟨k, z, h⟩ => ⟨⟨k, z⟩, h⟩, fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩⟩

/-- A path in the outgoing collars stays in one of them. -/
theorem exists_forall_mem_range {X : OpenClosedFamily α β n} {x y : ExtendedSimplex n × X.carrier}
    (p : Path x y) (hp : ∀ t, p t ∈ outgoingEnds X) : ∃ k, ∀ t, p t ∈ range (endMap X k) := by
  obtain ⟨k, hk⟩ := mem_outgoingEnds.1 (hp 0)
  have ho : ∀ l, IsOpen {t | p t ∈ range (endMap X l)} := fun l =>
    (isOpenEmbedding_endMap X l).isOpen_range.preimage p.continuous
  have hc : {t | p t ∈ range (endMap X k)}ᶜ = ⋃ l, ⋃ _ : l ≠ k, {t | p t ∈ range (endMap X l)} := by
    ext t
    simp only [mem_compl_iff, mem_iUnion, exists_prop]
    refine ⟨fun h => (mem_outgoingEnds.1 (hp t)).imp fun l hl => ⟨?_, hl⟩, ?_⟩
    · rintro rfl
      exact h hl
    · rintro ⟨l, hlk, u, hu⟩ ⟨v, hv⟩
      exact endMap_ne X l k hlk u v (hu.trans hv.symm)
  have h : IsClopen {t | p t ∈ range (endMap X k)} :=
    ⟨⟨hc ▸ isOpen_iUnion fun l => isOpen_iUnion fun _ => ho l⟩, ho k⟩
  rcases isClopen_iff.1 h with h | h
  · exact (h.le hk : (0 : unitInterval) ∈ (∅ : Set unitInterval)).elim
  · exact ⟨k, fun t => h.ge (mem_univ t)⟩

/-- The pair of a composite is glued from those of the pieces. -/
theorem isPairGluing_composite {X : OpenClosedFamily α β n} {Y : OpenClosedFamily β γ n}
    {Z : OpenClosedFamily α γ n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : OpenClosedFamily.IsComposite X Y Z i j) :
    IsPairGluing (outgoingEnds X) (outgoingEnds Y) (outgoingEnds Z) (totalMap h.left.1.1)
      (totalMap h.right.1.1) := by
  set f := totalMap h.left.1.1
  set g := totalMap h.right.1.1
  have hf : IsOpenEmbedding f := isOpenEmbedding_totalMap _
  have hg : IsOpenEmbedding g := isOpenEmbedding_totalMap _
  have hout : ∀ q, g q ∈ outgoingEnds Z ↔ q ∈ outgoingEnds Y := by
    rintro ⟨b, y⟩
    refine exists_congr fun k => exists_congr fun z => ?_
    change Z.outgoing k b z = j b y ↔ _
    rw [h.outgoing, (h.right.injective b).eq_iff]
  have hrange : ∀ q, q ∈ outgoingEnds Z → q ∈ range g := by
    rintro ⟨b, z⟩ ⟨k, w, hw⟩
    exact ⟨(b, Y.outgoing k b w), Prod.ext rfl ((h.outgoing k b w).symm.trans hw)⟩
  have hin : ∀ p q, f p = g q → p ∈ outgoingEnds X := by
    rintro ⟨b, x⟩ ⟨b', y⟩ hxy
    obtain ⟨rfl, hxy⟩ := Prod.mk.inj hxy
    obtain ⟨k, z, hz, -⟩ := (h.eq_iff b x y).1 hxy
    exact ⟨k, z, hz⟩
  refine ⟨hf, hg, ?_, isOpen_outgoingEnds Z, ?_, fun q => (hout q).symm, fun c => ?_⟩
  · rintro ⟨b, z⟩
    rcases h.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact .inl ⟨(b, x), rfl⟩
    · exact .inr ⟨(b, y), rfl⟩
  · refine fun q => ⟨?_, fun hq => ?_⟩
    · rintro ⟨k, z, hz⟩
      exact .inr ⟨(q.1, Y.incoming k q.1 z),
        Prod.ext rfl ((h.glue k q.1 z).symm.trans (congrArg (i q.1) hz))⟩
    · obtain ⟨r, hr⟩ := hq.elim (hrange _) id
      exact hin q r hr.symm
  · let a := fun k => totalMap (Y.isCollar_incoming k).1
    obtain ⟨e, he⟩ := X.exists_cocycle_outgoing fun k =>
      (relRestrict (a k) (mapsTo_empty _ ∅)).φ₁
        ⟨c.1, c.2.trans, c.2.homotopic, fun p hp => (hp 0).elim⟩
    have key : ∀ {x y x' y'} (p : Path x y) (q : Path x' y'), (∀ t, f (p t) = g (q t)) →
        e.1 _ _ p = c.1 _ _ q := fun p q hpq => by
      obtain ⟨k, hk⟩ := exists_forall_mem_range p fun t => hin _ _ (hpq t)
      let r := liftPath (isOpenEmbedding_endMap X k) p hk
      have hr : ∀ t, endMap X k (r t) = p t := apply_liftPath (isOpenEmbedding_endMap X k) p hk
      refine (VanKampen.congr_of_forall_eq e.1 _ (r.map (endMap X k).continuous)
        fun t => (hr t).symm).trans ((he k r).trans
          (VanKampen.congr_of_forall_eq c.1 _ _ fun t => hg.injective ?_))
      exact (Prod.ext rfl (h.glue k _ _).symm : g (a k (r t)) = f (endMap X k (r t))).trans
        ((congrArg f (hr t)).trans (hpq t))
    refine ⟨⟨e.1, e.2.trans, e.2.homotopic, fun p hp => ?_⟩, key⟩
    let q := liftPath hg (p.map f.continuous) fun t => hrange _ (hp t)
    have hq : ∀ t, g (q t) = f (p t) := apply_liftPath hg (p.map f.continuous) _
    rw [key p q fun t => (hq t).symm]
    exact c.2.eq_zero q fun t => (hout _).1 (by
      rw [hq]
      exact hp t)

/-- The pair of a disjoint union is glued from those of the summands, the second one first. -/
theorem isPairGluing_union {X : OpenClosedFamily α α' n} {Y : OpenClosedFamily β β' n}
    {Z : OpenClosedFamily (α.union β) (α'.union β') n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    (h : OpenClosedFamily.IsUnion X Y Z i j) :
    IsPairGluing (outgoingEnds Y) (outgoingEnds X) (outgoingEnds Z) (totalMap h.right.1.1)
      (totalMap h.left.1.1) := by
  have hne : ∀ p q, totalMap h.right.1.1 p ≠ totalMap h.left.1.1 q := by
    rintro ⟨b, y⟩ ⟨b', x⟩ hxy
    obtain ⟨rfl, hxy⟩ := Prod.mk.inj hxy
    exact h.ne b x y hxy.symm
  refine ⟨isOpenEmbedding_totalMap _, isOpenEmbedding_totalMap _, ?_, isOpen_outgoingEnds Z, ?_, ?_,
    fun c => ⟨0, fun p q hpq => (hne _ _ (hpq 0)).elim⟩⟩
  · rintro ⟨b, z⟩
    rcases h.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact .inr ⟨(b, x), rfl⟩
    · exact .inl ⟨(b, y), rfl⟩
  · rintro ⟨b, y⟩
    rw [totalMap_apply, mk_mem_outgoingEnds_iff, mk_mem_outgoingEnds_iff]
    constructor
    · rintro ⟨p, rfl⟩
      exact .inl ⟨_, h.outPoint_inr b p⟩
    · rintro (⟨p, hp⟩ | ⟨q, hq⟩)
      · exact (h.outPoint_eq_right_iff.1 hp).imp fun _ => And.right
      · exact (hne (b, y) _ hq.symm).elim
  · rintro ⟨b, x⟩
    rw [totalMap_apply, mk_mem_outgoingEnds_iff, mk_mem_outgoingEnds_iff]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, h.outPoint_inl b p⟩
    · rintro ⟨p, hp⟩
      exact (h.outPoint_eq_left_iff.1 hp).imp fun _ => And.right

end Gluing

end FurtherNotions.OpenClosedModuli
