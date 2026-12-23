/-
A seam passes the crossing of two other seams.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.MoveCells

/-!
# Three seams separated by an open cut

* `FoamCat.SpaceFoam.foamEq_passing`: a seam on one side of an open cut passes the crossing of two
  seams on the other side.
* `FoamCat.SpaceFoam.foamEq_triple`: a seam passes the crossing of two others when an open cut lies
  between the three.
-/

universe u

open PresentedBicategory
open scoped symmDiff

namespace FoamCat.SpaceFoam

variable {N n m e f g : ℕ} {S : Finset ℕ} {k : Type u} [CommRing k]

/-- A seam passes the crossing of two others from which an open cut on its right separates it. -/
theorem foamEq_passing_left (hm : m ∈ S) (he : 0 < e ∧ e < m) (hf : m < f ∧ f < N)
    (hg : m < g ∧ g < N) (hfg : f ≠ g) (hle : leftOfCut 0 S e + rightOfCut m S e ≤ n)
    (hS : IsThin N n (S \ {f, g})) :
    FoamEq k n (region 0 N S) (web N S [e, f, g]) (web N S [g, f, e])
      (pictureCell k N S [([e], .cross f g, []), ([], .cross e g, [f]), ([g], .cross e f, [])])
      (pictureCell k N S
        [([], .cross e f, [g]), ([f], .cross e g, []), ([], .cross f g, [e])]) := by
  have hmN := hf.1.trans hf.2
  have hσ := crossingCell_mem (k := k) (i := m) (S := S) le_rfl hf hg hfg hS
  have hw := seamVertex_fits (n := n) (i := 0) (j := m) (S := S) he.1 he.2 hle
  have hTS : ∀ x ∈ S \ {f, g}, x ∈ S ∧ x ≠ f ∧ x ≠ g := by simp
  have hwf := leftOfCut_add_rightOfCut_le (S := S) le_rfl hf.1 hf.2 hS (by simp)
    fun x hx => (hTS x hx).1
  have hwg := leftOfCut_add_rightOfCut_le (S := S) le_rfl hg.1 hg.2 hS (by simp)
    fun x hx => (hTS x hx).1
  have hwf' := leftOfCut_add_rightOfCut_le (S := S ∆ {g}) le_rfl hf.1 hf.2 hS (by simp)
    fun x hx => (mem_toggle_iff (hTS x hx).2.2).2 (hTS x hx).1
  have ag := wordAct_seamWord (n := n) hg.1 hg.2 hwg
  have af := wordAct_seamWord (n := n) hf.1 hf.2 hwf
  have af' := wordAct_seamWord (n := n) hf.1 hf.2 hwf'
  have hx : wordAct (webAct n) (seamWord m N (S ∆ {g}) f ++ seamWord m N S g)
      (some (facets S m N)) = some (facets (S ∆ {g} ∆ {f}) m N) := by
    rw [wordAct_append]
    simpa only [region] using (congrArg _ ag).trans af'
  have key := slideLeftVertex_natural (k := k) (beforeCut 0 S e) (seamVertex 0 m S e)
    (afterCut m S e) [] hw hx hσ
  have hin := (facets_eq_input (S := S) he.1 he.2).symm
  have hout := (facets_toggle_eq_output (S := S) he.1 he.2).symm
  have lin : (beforeCut 0 S e).length + (seamVertex 0 m S e).input.length +
      (afterCut m S e).length = (facets S 0 m).length := by
    rw [← hin]
    simp [Nat.add_assoc]
  have lout : (beforeCut 0 S e).length + (seamVertex 0 m S e).output.length +
      (afterCut m S e).length = (facets (S ∆ {e}) 0 m).length := by
    rw [← hout]
    simp [Nat.add_assoc]
  have sg := slideLeftVertex_seamWord (k := k) (n := n) (Nat.zero_le m) hmN.le hm he hg
  have sf := slideLeftVertex_seamWord (k := k) (n := n) (Nat.zero_le m) hmN.le hm he hf
  have hmg : m ∈ S ∆ {g} := (mem_toggle_iff hg.1.ne).2 hm
  have hmf : m ∈ S ∆ {f} := (mem_toggle_iff hf.1.ne).2 hm
  have hme : m ∈ S ∆ {e} := (mem_toggle_iff he.2.ne').2 hm
  have sg' := slideLeftVertex_seamWord (k := k) (n := n) (Nat.zero_le m) hmN.le hmf he hg
  have sf' := slideLeftVertex_seamWord (k := k) (n := n) (Nat.zero_le m) hmN.le hmg he hf
  obtain ⟨b₁, b₂, b₃⟩ := between_congr (i := 0) (j := m) (S := S ∆ {g}) (T := S)
    (fun x _ hx => mem_toggle_iff (by omega)) he.1 he.2
  obtain ⟨c₁, c₂, c₃⟩ := between_congr (i := 0) (j := m) (S := S ∆ {f}) (T := S)
    (fun x _ hx => mem_toggle_iff (by omega)) he.1 he.2
  rw [b₁, b₂, b₃] at sf'
  rw [c₁, c₂, c₃] at sg'
  have h₁ := sheeted_crossingCell_left (k := k) (i := 0) (j := N) (Nat.zero_le m) hm hf.1 hg.1
  have h₂ := sheeted_crossingCell_left (k := k) (i := 0) (j := N) (Nat.zero_le m) hme hf.1 hg.1
  rw [← crossingCell_congr (S := S) (fun x hx _ => (mem_toggle_iff (by omega)).symm) hfg hf hg]
    at h₂
  have step : ∀ {T : Finset ℕ}, m ∈ T → (∀ x, x < m → (x ∈ S ↔ x ∈ T)) →
      [(seamVertex 0 m S e).step (beforeCut 0 S e).length] = seamWord 0 N T e := fun hT h => by
    rw [← seamWord_eq he.1 he.2, seamWord_right hmN.le hm he.2,
      seamWord_congr_left hm hT h hmN.le he.1 he.2]
  have m₁ : ∀ {c : ℕ} {T : Finset ℕ}, m < c ∧ c < N → m ∈ T → (∀ x, x < m → (x ∈ T ↔ x ∈ S)) →
      (seamWord m N T c).map (WebStep.shift (facets S 0 m).length) = seamWord 0 N T c :=
    fun hc hT h => map_shift_seamWord' hT (fun _ _ => Iff.rfl) h hc.1 hc.2
  have m₂ : ∀ {c : ℕ} {T : Finset ℕ}, m < c ∧ c < N → m ∈ T → (∀ x, x < m → (x ∈ T ↔ x ∈ S)) →
      (seamWord m N T c).map (WebStep.shift (facets (S ∆ {e}) 0 m).length) =
        seamWord 0 N (T ∆ {e}) c :=
    fun hc hT h => map_shift_seamWord' ((mem_toggle_iff he.2.ne').2 hT)
      (fun x hx => mem_toggle_iff (by omega)) (fun x hx => by simp [Finset.mem_symmDiff, h x hx])
      hc.1 hc.2
  rw [slideLeftVertex_append _ _ _ _ _ (by simpa only [region] using af),
    slideLeftVertex_append _ _ _ _ _ (by simpa only [region] using ag), hin, hout, lin, lout,
    sg, sf, sf', sg', h₁, h₂, List.map_append, List.map_append] at key
  rw [← List.singleton_append (l := _ ++ _)] at key
  have t : ∀ {c : ℕ}, m < c → ∀ x, x < m → (x ∈ S ∆ {c} ↔ x ∈ S) := fun hc x hx =>
    mem_toggle_iff (by omega)
  rw [m₁ hf hmg (t hg.1), m₁ hg hm fun _ _ => Iff.rfl, m₂ hg hmf (t hf.1),
    m₂ hf hm fun _ _ => Iff.rfl, m₁ hf hm fun _ _ => Iff.rfl, m₂ hf hmg (t hg.1),
    step hm fun _ _ => Iff.rfl] at key
  have hgf : m ∈ S ∆ {g} ∆ {f} := (mem_toggle_iff hf.1.ne).2 hmg
  have r₁ := seamWord_congr_left (S := S ∆ {g} ∆ {f}) (T := S) hgf hm (fun x hx => by
    rw [mem_toggle_iff (by omega), mem_toggle_iff (by omega)]) hmN.le he.1 he.2
  have r₂ : S ∆ {f} ∆ {g} = S ∆ {g} ∆ {f} := toggle_comm _ _ _
  have hreg : region 0 N S = some (facets S 0 m ++ facets S m N) := by
    rw [region, facets_append (Nat.zero_le m) hmN.le hm]
  simpa [pictureCell, layerCell, nodeCell, Node.dom, r₁, r₂, hreg, toggle_comm S f e, mul_assoc]
    using key

/-- A seam passes the crossing of two others from which an open cut on its left separates it. -/
theorem foamEq_passing_right (hm : m ∈ S) (he : m < e ∧ e < N) (hf : 0 < f ∧ f < m)
    (hg : 0 < g ∧ g < m) (hfg : f ≠ g) (hle : leftOfCut m S e + rightOfCut N S e ≤ n)
    (hS : IsThin N n (S \ {f, g})) :
    FoamEq k n (region 0 N S) (web N S [e, f, g]) (web N S [g, f, e])
      (pictureCell k N S [([e], .cross f g, []), ([], .cross e g, [f]), ([g], .cross e f, [])])
      (pictureCell k N S
        [([], .cross e f, [g]), ([f], .cross e g, []), ([], .cross f g, [e])]) := by
  have h0m := hf.1.trans hf.2
  have hmN := he.1.trans he.2
  have hTS : ∀ x ∈ S \ {f, g}, x ∈ S ∧ x ≠ f ∧ x ≠ g := by simp
  have hσ := crossingCell_mem (k := k) (i := 0) (j := m) (S := S) hmN.le hf hg hfg hS
  have hw := seamVertex_fits (n := n) (i := m) (j := N) (S := S) he.1 he.2 hle
  have hwf := leftOfCut_add_rightOfCut_le (S := S) hmN.le hf.1 hf.2 hS (by simp)
    fun x hx => (hTS x hx).1
  have hwg := leftOfCut_add_rightOfCut_le (S := S) hmN.le hg.1 hg.2 hS (by simp)
    fun x hx => (hTS x hx).1
  have hwf' := leftOfCut_add_rightOfCut_le (S := S ∆ {g}) hmN.le hf.1 hf.2 hS (by simp)
    fun x hx => (mem_toggle_iff (hTS x hx).2.2).2 (hTS x hx).1
  have ag := wordAct_seamWord (n := n) hg.1 hg.2 hwg
  have af := wordAct_seamWord (n := n) hf.1 hf.2 hwf
  have af' := wordAct_seamWord (n := n) hf.1 hf.2 hwf'
  have hx : wordAct (webAct n) (seamWord 0 m (S ∆ {g}) f ++ seamWord 0 m S g)
      (some (facets S 0 m)) = some (facets (S ∆ {g} ∆ {f}) 0 m) := by
    rw [wordAct_append]
    simpa only [region] using (congrArg _ ag).trans af'
  have key := slideRightVertex_natural (k := k) [] (beforeCut m S e) (seamVertex m N S e)
    (afterCut N S e) hw hx hσ
  have hin := (facets_eq_input (S := S) he.1 he.2).symm
  have hout := (facets_toggle_eq_output (S := S) he.1 he.2).symm
  have hmg : m ∈ S ∆ {g} := (mem_toggle_iff hg.2.ne').2 hm
  have hmf : m ∈ S ∆ {f} := (mem_toggle_iff hf.2.ne').2 hm
  have hme : m ∈ S ∆ {e} := (mem_toggle_iff he.1.ne).2 hm
  have hgf : m ∈ S ∆ {g} ∆ {f} := (mem_toggle_iff hf.2.ne').2 hmg
  have sg := slideRightVertex_seamWord (k := k) (n := n) (Nat.zero_le m) hmN.le hm he hg
  have sf := slideRightVertex_seamWord (k := k) (n := n) (Nat.zero_le m) hmN.le hm he hf
  have sg' := slideRightVertex_seamWord (k := k) (n := n) (Nat.zero_le m) hmN.le hmf he hg
  have sf' := slideRightVertex_seamWord (k := k) (n := n) (Nat.zero_le m) hmN.le hmg he hf
  obtain ⟨b₁, b₂, b₃⟩ := between_congr (i := m) (j := N) (S := S ∆ {g}) (T := S)
    (fun x hx _ => mem_toggle_iff (by omega)) he.1 he.2
  obtain ⟨c₁, c₂, c₃⟩ := between_congr (i := m) (j := N) (S := S ∆ {f}) (T := S)
    (fun x hx _ => mem_toggle_iff (by omega)) he.1 he.2
  rw [b₁, b₂, b₃] at sf'
  rw [c₁, c₂, c₃] at sg'
  have h₁ := sheeted_crossingCell_right (k := k) (i := 0) (j := N) hmN.le hm hf.2 hg.2
  have h₂ := sheeted_crossingCell_right (k := k) (i := 0) (j := N) hmN.le hme hf.2 hg.2
  rw [← crossingCell_congr (S := S) (fun x _ hx => (mem_toggle_iff (by omega)).symm) hfg hf hg]
    at h₂
  have step : ∀ {U : Finset ℕ}, m ∈ U → (∀ x, m < x → (x ∈ U ↔ x ∈ S)) →
      [(seamVertex m N S e).step ((facets U 0 m).length + (beforeCut m S e).length)] =
        seamWord 0 N U e := fun hU h => by
    rw [← map_shift_seamWord' hU h (fun _ _ => Iff.rfl) he.1 he.2, seamWord_eq he.1 he.2]
    simp [Vertex.shift_step]
  have shift : ∀ w : List WebStep, w.map (WebStep.shift 0) = w := fun w => by
    rw [List.map_congr_left (g := id) fun x _ => by cases x <;> simp [WebStep.shift], List.map_id]
  rw [slideRightVertex_append _ _ _ _ _ (by simpa only [region] using af),
    slideRightVertex_append _ _ _ _ _ (by simpa only [region] using ag), hin, hout,
    sg, sf, sf', sg', h₁, h₂, List.map_append, List.map_append,
    ← List.singleton_append (l := _ ++ _)] at key
  simp only [List.length_nil, Nat.zero_add, shift, step hm fun _ _ => Iff.rfl,
    step hgf fun x hx => by rw [mem_toggle_iff (by omega), mem_toggle_iff (by omega)],
    seamWord_right hmN.le hm hf.2, seamWord_right hmN.le hm hg.2, seamWord_right hmN.le hmg hf.2,
    seamWord_right hmN.le hmf hg.2] at key
  have r : ∀ {T : Finset ℕ} {c : ℕ}, m ∈ T → 0 < c ∧ c < m →
      seamWord 0 N (T ∆ {e}) c = seamWord 0 N T c := fun hT hc =>
    seamWord_congr_left ((mem_toggle_iff he.1.ne).2 hT) hT
      (fun x hx => mem_toggle_iff (by omega)) hmN.le hc.1 hc.2
  have hreg : region 0 N S = some (facets S 0 m ++
      (beforeCut m S e ++ ((seamVertex m N S e).input ++ afterCut N S e))) := by
    rw [region, facets_append (Nat.zero_le m) hmN.le hm, ← hin]
    simp
  simpa [pictureCell, layerCell, nodeCell, Node.dom, hreg, toggle_comm S e f, toggle_comm S f g,
    r hm hf, r hmg hf, r hmf hg, mul_assoc] using key

/-- A seam passes the crossing of two others from which an open cut separates it. -/
theorem foamEq_passing (hm : m ∈ S) (hs : e < m ∧ m < f ∧ m < g ∨ m < e ∧ f < m ∧ g < m)
    (he : 0 < e ∧ e < N) (hf : 0 < f ∧ f < N) (hg : 0 < g ∧ g < N) (hfg : f ≠ g)
    (hS : IsThin N n (S \ {e, f, g})) :
    FoamEq k n (region 0 N S) (web N S [e, f, g]) (web N S [g, f, e])
      (pictureCell k N S [([e], .cross f g, []), ([], .cross e g, [f]), ([g], .cross e f, [])])
      (pictureCell k N S
        [([], .cross e f, [g]), ([f], .cross e g, []), ([], .cross f g, [e])]) := by
  have hS' : IsThin N n (S \ {f, g}) := hS.mono fun x => by simp +contextual
  have hT : e ∉ S \ {e, f, g} := by simp
  have hT' : ∀ x ∈ S \ {e, f, g}, x ∈ S := fun x hx => (Finset.mem_sdiff.1 hx).1
  rcases hs with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact foamEq_passing_left hm ⟨he.1, h₁⟩ ⟨h₂, hf.2⟩ ⟨h₃, hg.2⟩ hfg
      (leftOfCut_add_rightOfCut_le (by omega) he.1 h₁ hS hT hT') hS'
  · exact foamEq_passing_right hm ⟨h₁, he.2⟩ ⟨hf.1, h₂⟩ ⟨hg.1, h₃⟩ hfg
      (leftOfCut_add_rightOfCut_le le_rfl h₁ he.2 hS hT hT') hS'

/-- Two crossings of seams separated by an open cut cancel, beside other seams. -/
theorem foamEq_bigon' {u v : List ℕ} {c d : ℕ} (h : IsLayer N n S (u, .cross c d, v))
    (hm : m ∈ openAt S v) (hcm : c < m ∧ m < d ∨ d < m ∧ m < c) :
    FoamEq k n (region 0 N S) (web N S (u ++ [c, d] ++ v)) (web N S (u ++ [c, d] ++ v))
      (pictureCell k N S [(u, .cross c d, v), (u, .cross d c, v)]) 1 := by
  obtain ⟨-, h₁, hv⟩ := isLayer_beside (u' := []) (v' := []).1 (by simpa using h)
  have := foamEq_beside (k := k) (A := [([], .cross c d, []), ([], .cross d c, [])]) (B := [])
    (x := [c, d]) (y := [c, d]) (by simp [Node.dom, Node.cod]) rfl u hv
    (by simpa [pictureCell] using foamEq_bigon (k := k) h₁ hm hcm)
  simpa [pictureCell] using this

/-- A seam passes the crossing of two others when an open cut lies between the three. -/
theorem foamEq_triple {c d : ℕ} (hm : m ∈ S) (hs : Separates m [c, d, e])
    (hd : [c, d, e].Nodup) (hN : ∀ x ∈ [c, d, e], 0 < x ∧ x < N) (hS : IsThin N n (S \ {c, d, e})) :
    FoamEq k n (region 0 N S) (web N S [c, d, e]) (web N S [e, d, c])
      (pictureCell k N S [([], .cross c d, [e]), ([d], .cross c e, []), ([], .cross d e, [c])])
      (pictureCell k N S
        [([c], .cross d e, []), ([], .cross c e, [d]), ([e], .cross c d, [])]) := by
  have layer : ∀ {u v : List ℕ} {x y : ℕ}, x ≠ y → u ++ [x, y] ++ v ⊆ [c, d, e] →
      IsLayer N n S (u, .cross x y, v) := fun hxy h => isLayer_of_isThin hxy h hN hS (by simp)
  have hmv : ∀ {v : List ℕ}, v ⊆ [c, d, e] → m ∈ openAt S v := fun h =>
    (mem_openAt fun hv => hs.1 (h hv)).2 hm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨hcd, hce⟩, hde⟩ := hd
  have hs' : (c < m ∧ m < d ∧ m < e ∨ m < c ∧ d < m ∧ e < m) ∨
      (d < m ∧ m < c ∧ m < e ∨ m < d ∧ c < m ∧ e < m) ∨
      (e < m ∧ m < c ∧ m < d ∨ m < e ∧ c < m ∧ d < m) := by
    simp [Separates] at hs
    omega
  rcases hs' with hs' | hs' | hs'
  · exact (foamEq_passing hm hs' (hN _ (by simp)) (hN _ (by simp)) (hN _ (by simp)) hde hS).symm
  · have h := foamEq_passing (k := k) hm hs' (hN d (by simp)) (hN c (by simp)) (hN e (by simp)) hce
      (by rwa [Finset.insert_comm])
    have b₁ := foamEq_bigon' (k := k) (u := []) (v := [e]) (layer hcd (by simp)) (hmv (by simp))
      (by omega)
    have b₂ := foamEq_bigon' (k := k) (u := [e]) (v := []) (layer (Ne.symm hcd) (by simp))
      (hmv (by simp)) (by omega)
    have m₁ := pictureCell_mem (k := k) (x := [c, d, e]) (y := [d, c, e])
      (D := [([], .cross c d, [e])]) (by simp [Node.dom, Node.cod])
      (by simpa using layer hcd (by simp))
    have m₂ := pictureCell_mem (k := k) (x := [e, c, d]) (y := [e, d, c])
      (D := [([e], .cross c d, [])]) (by simp [Node.dom, Node.cod])
      (by simpa using layer hcd (by simp))
    have m₃ := pictureCell_mem (k := k) (x := [c, d, e]) (y := [e, c, d])
      (D := [([c], .cross d e, []), ([], .cross c e, [d])]) (by simp [Node.dom, Node.cod])
      (by simpa using ⟨layer hde (by simp), layer hce (by simp)⟩)
    have m₄ := pictureCell_mem (k := k) (x := [d, c, e]) (y := [e, d, c])
      (D := [([d], .cross c e, []), ([], .cross d e, [c])]) (by simp [Node.dom, Node.cod])
      (by simpa using ⟨layer hce (by simp), layer hde (by simp)⟩)
    have key := FoamEq.turn_square m₁ m₃ m₄ m₂
      (R := pictureCell k N S [([], .cross d c, [e])])
      (R' := pictureCell k N S [([e], .cross d c, [])])
      (by simpa [← pictureCell_append] using b₁) (by simpa [← pictureCell_append] using b₂)
      (by simpa [← pictureCell_append] using h)
    simpa [← pictureCell_append] using key.symm
  · have h := foamEq_passing (k := k) hm hs' (hN e (by simp)) (hN c (by simp)) (hN d (by simp)) hcd
      (hS.mono fun x => by simp +contextual)
    have b₁ := foamEq_bigon' (k := k) (u := [c]) (v := []) (layer hde (by simp)) (hmv (by simp))
      (by omega)
    have b₂ := foamEq_bigon' (k := k) (u := []) (v := [d]) (layer hce (by simp)) (hmv (by simp))
      (by omega)
    have b₃ := foamEq_bigon' (k := k) (u := []) (v := [c]) (layer (Ne.symm hde) (by simp))
      (hmv (by simp)) (by omega)
    have b₄ := foamEq_bigon' (k := k) (u := [d]) (v := []) (layer (Ne.symm hce) (by simp))
      (hmv (by simp)) (by omega)
    have m₁ := pictureCell_mem (k := k) (x := [c, d, e]) (y := [d, c, e])
      (D := [([], .cross c d, [e])]) (by simp [Node.dom, Node.cod])
      (by simpa using layer hcd (by simp))
    have m₂ := pictureCell_mem (k := k) (x := [e, c, d]) (y := [e, d, c])
      (D := [([e], .cross c d, [])]) (by simp [Node.dom, Node.cod])
      (by simpa using layer hcd (by simp))
    have m₃ := pictureCell_mem (k := k) (x := [c, d, e]) (y := [e, c, d])
      (D := [([c], .cross d e, []), ([], .cross c e, [d])]) (by simp [Node.dom, Node.cod])
      (by simpa using ⟨layer hde (by simp), layer hce (by simp)⟩)
    have m₄ := pictureCell_mem (k := k) (x := [d, c, e]) (y := [e, d, c])
      (D := [([d], .cross c e, []), ([], .cross d e, [c])]) (by simp [Node.dom, Node.cod])
      (by simpa using ⟨layer hce (by simp), layer hde (by simp)⟩)
    have m₅ := pictureCell_mem (k := k) (x := [c, d, e]) (y := [c, e, d])
      (D := [([c], .cross d e, [])]) (by simp [Node.dom, Node.cod])
      (by simpa using layer hde (by simp))
    have m₆ := pictureCell_mem (k := k) (x := [c, e, d]) (y := [c, d, e])
      (D := [([c], .cross e d, [])]) (by simp [Node.dom, Node.cod])
      (by simpa using layer (Ne.symm hde) (by simp))
    have m₇ := pictureCell_mem (k := k) (x := [e, d, c]) (y := [d, e, c])
      (D := [([], .cross e d, [c])]) (by simp [Node.dom, Node.cod])
      (by simpa using layer (Ne.symm hde) (by simp))
    have m₈ := pictureCell_mem (k := k) (x := [d, e, c]) (y := [e, d, c])
      (D := [([], .cross d e, [c])]) (by simp [Node.dom, Node.cod])
      (by simpa using layer hde (by simp))
    have i₁ := FoamEq.mul_nested m₅ m₆ (B := pictureCell k N S [([], .cross c e, [d])])
      (B' := pictureCell k N S [([], .cross e c, [d])]) (by simpa [← pictureCell_append] using b₁)
      (by simpa [← pictureCell_append] using b₂)
    have i₂ := FoamEq.mul_nested m₇ m₈ (B := pictureCell k N S [([d], .cross e c, [])])
      (B' := pictureCell k N S [([d], .cross c e, [])]) (by simpa [← pictureCell_append] using b₃)
      (by simpa [← pictureCell_append] using b₄)
    have key := FoamEq.turn_square m₃ m₁ m₂ m₄
      (R := pictureCell k N S [([], .cross e c, [d]), ([c], .cross e d, [])])
      (R' := pictureCell k N S [([], .cross e d, [c]), ([d], .cross e c, [])])
      (by simpa [← pictureCell_append] using i₁) (by simpa [← pictureCell_append] using i₂)
      (by simpa [← pictureCell_append] using h)
    simpa [← pictureCell_append] using key

end FoamCat.SpaceFoam
