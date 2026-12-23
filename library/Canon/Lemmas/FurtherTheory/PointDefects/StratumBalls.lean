import Canon.Lemmas.FurtherTheory.PointDefects.BallChange
import Canon.Lemmas.FurtherTheory.PointDefects.PointAlgebra
import Canon.Lemmas.FurtherTheory.PointDefects.StratumLinks

/-!
# Balls around points of strata

The ball around a point of a stratum is the cone on its boundary, so an isomorphism of boundaries
extends to the balls.

* `FurtherTheory.equivalent_of_isStratumBall`: the spheres around points of one stratum.
* `FurtherTheory.toHom_comp_isoHom_of_isStratumBall`: an isomorphism of two spheres turns the ball
  around a point of a stratum on the first into that on the second.
-/

open Finset CategoryTheory DefectTQFT DefectTQFT.StratifiedComplex FurtherTheory.RTDefect
open FurtherTheory.PointDefects

universe u

namespace FurtherTheory

variable {n : ℕ} {D : DefectTQFT.DefectData.{u} (n + 1)} {S L : DefectObj D}
  {B : DefectBordism (DefectObj.empty D) S} {T : DefectBordism (DefectObj.empty D) L}

/-- The link of an inner apex of a bordism that is the cone on its boundary is the boundary, with
its strata reversed. -/
theorem link_eq_reverse_map {a : ℕ} (hcone : IsConeAt B.complex a)
    (ha : a ∉ B.outMap '' S.complex.vertices)
    (hbase : ∀ s ∈ B.complex.faces, a ∉ s → ∃ t ∈ S.complex.faces, t.image B.outMap = s) :
    B.complex.link a = S.complex.reverse.map B.outMap := by
  have hat : ∀ t ∈ S.complex.faces, a ∉ t.image B.outMap := fun t ht h => by
    obtain ⟨v, hv, hva⟩ := mem_image.1 h
    exact ha ⟨v, mem_vertices_of_mem ht hv, hva⟩
  have hmem : ∀ t ∈ S.complex.faces, t.image B.outMap ∈ B.complex.faces := fun t ht => by
    rw [mem_faces, B.label_out t ht]
    exact ht
  have hlab : ∀ s ∈ S.complex.faces,
      (B.complex.link a).label (s.image B.outMap) = S.complex.label s := fun s hs => by
    rw [hcone.label_link (hmem s hs) (hat s hs), B.label_out s hs]
  refine eq_map (P := S.complex.reverse) B.injOn_out hlab
    (fun t ht => hbase t (hcone.mem_faces_link.1 ht).1 (hcone.mem_faces_link.1 ht).2)
    fun s hs => ?_
  have hs' : S.complex.IsTop s := isTop_reverse.1 hs
  have hsf := hs'.mem_faces
  have htop : (B.complex.link a).IsTop (s.image B.outMap) := by
    obtain ⟨y, hy, hyc⟩ := hs'
    exact ⟨y, (hlab s hsf).trans hy, by
      rwa [card_image_of_injOn (B.injOn_out.mono fun v hv => mem_vertices_of_mem hsf hv)]⟩
  have h1 := cofaceSign_outMap B hs' ⟨hat s hsf, hcone.label_insert _ (hmem s hsf)
    fun h => hat s hsf (h ▸ mem_singleton_self a)⟩
  rw [cofaceSign_eq] at h1
  rw [orient_link htop, h1, orient_reverse hs', neg_mul]

/-- The sphere around a point of a stratum is a join. -/
theorem exists_joinSphere_of_isStratumBall {x : Σ i, D.Label i} (hB : IsStratumBall B x) :
    ∃ o R, Equivalent S.complex (joinSphere 1 x o R) := by
  obtain ⟨a, ha, hBa, hBl, hBb⟩ := hB
  obtain ⟨y, o, hy, -, h⟩ := B.isModelled a hBa.apex
    (fun ⟨_, hv, _⟩ => nomatch (show false = true from hv)) ha
  obtain rfl := Option.some_inj.1 (hBl.symm.trans hy)
  obtain ⟨R, e⟩ : ∃ R, Equivalent (B.complex.link a) (joinSphere 1 x o R) := by
    rcases h with ⟨-, -, e⟩ | ⟨i, y, ε, R, rfl, -, -, -, -, e⟩
    exacts [⟨_, e⟩, ⟨R, e⟩]
  rw [link_eq_reverse_map hBa ha hBb] at e
  obtain ⟨e⟩ := equivalence_equivalent.trans
    (exists_iso_map S.complex.reverse B.injOn_out).nonempty e
  exact ⟨-o, R, ⟨reverse_joinSphere 1 x o R ▸ reverse_reverse_eq S.complex ▸ e.reverse⟩⟩

/-- The spheres around points of one stratum of positive dimension are isomorphic. -/
theorem equivalent_of_isStratumBall {x : Σ i, D.Label i} (hx : 1 ≤ (x.1 : ℕ))
    (hB : IsStratumBall B x) (hT : IsStratumBall T x) :
    Equivalent S.complex L.complex := by
  obtain ⟨a, ha, hBa, hBl, hBb⟩ := hB
  obtain ⟨b, hb, hTb, hTl, hTb'⟩ := hT
  have hin : ∀ {S : DefectObj D} (B : DefectBordism (DefectObj.empty D) S) (a : ℕ),
      a ∉ B.inMap '' (DefectObj.empty D).complex.vertices := fun B a ⟨_, hv, _⟩ =>
    nomatch (show false = true from hv)
  have h := equivalent_link (B.isModelled a hBa.apex (hin B a) ha)
    (T.isModelled b hTb.apex (hin T b) hb) hBl hTl hx
  rw [link_eq_reverse_map hBa ha hBb, link_eq_reverse_map hTb hb hTb'] at h
  exact equivalent_of_reverse (equivalence_equivalent.trans
    (exists_iso_map S.complex.reverse B.injOn_out).nonempty (equivalence_equivalent.trans h
      (equivalence_equivalent.symm (exists_iso_map L.complex.reverse T.injOn_out).nonempty)))

/-- **Balls around points of a stratum** of positive dimension: an isomorphism of their boundaries
turns one into the other. -/
theorem toHom_comp_isoHom_of_isStratumBall {x : Σ i, D.Label i} (hx : 1 ≤ (x.1 : ℕ))
    (hB : IsStratumBall B x) (hT : IsStratumBall T x) (e : Iso S.complex L.complex) :
    B.toHom ≫ isoHom e = T.toHom := by
  obtain ⟨a, ha, hBa, hBl, hBb⟩ := hB
  obtain ⟨b, hb, hTb, hTl, hTb'⟩ := hT
  obtain ⟨F, hF⟩ := exists_isAlong_map e.reverse B.injOn_out T.injOn_out
  have hm : ∀ {S : DefectObj D}, Marks S.complex S.complex.reverse id := fun {S} =>
    ⟨Set.injOn_id _, fun s hs => by rwa [image_id]⟩
  have hid : ∀ {S : DefectObj D} (z : S.complex.Space),
      markPoint id S.complex.vertexFinset z.1 = z.1 := fun {S} z => by
    rw [markPoint_id]
    exact funext fun v => ite_eq_left_iff.2 fun hv => (z.2.2.1 v hv).symm
  have hF' := hF (R := S.complex) (R' := L.complex) (h := e.toHomeomorph) hm hm fun z y hy => by
    rw [hid] at hy ⊢
    exact congrArg (fun y => (e.toHomeomorph y).1) (Subtype.ext hy)
  have hBk := link_eq_reverse_map hBa ha hBb
  have hTk := link_eq_reverse_map hTb hb hTb'
  obtain ⟨f, hf⟩ : ∃ f : Iso (B.complex.link a) (T.complex.link b),
      IsAlong (R := S.complex) (R' := L.complex) f B.outMap T.outMap e.toHomeomorph := by
    rw [hBk, hTk]
    exact ⟨F, hF'⟩
  have h1 : ∀ {K : StratifiedComplex D.Label 0} {a : ℕ}, K.label {a} = some x →
      K.orient {a} = 1 := fun {K a} h => K.orient_eq_one _ fun y hy => by
    obtain rfl := Option.some_inj.1 (h.symm.trans hy)
    rw [card_singleton]
    omega
  obtain ⟨E, -, hE⟩ := exists_iso_of_isConeAt hBa hTb f (hBl.trans hTl.symm)
    ((h1 hBl).trans (h1 hTl).symm)
  have hE' : IsAlong E B.outMap T.outMap e.toHomeomorph := fun z y hy => by
    obtain ⟨w, hw⟩ := (show Marks S.complex (B.complex.link a) B.outMap from
      ⟨B.injOn_out, fun s hs => hBk ▸ (mem_faces_map B.injOn_out).2 ⟨s, hs, rfl⟩⟩).exists_point z
    exact (hE w y (hy.trans hw.symm)).trans (hf z w hw)
  have key : IsoAlong B.toPrebordism T.toPrebordism
      (Iso.refl (DefectObj.empty D).complex).toHomeomorph e.toHomeomorph :=
    ⟨E, And.intro (fun z => nomatch (show false = true from z.2.2.2.1)) hE'⟩
  have := isoHom_comp_toHom key
  rwa [isoHom_refl, Category.id_comp, eq_comm] at this

end FurtherTheory
