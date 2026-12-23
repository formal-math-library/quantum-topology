/-
Data of the scan of the diagram with 38 crossings, part 1.
-/
import Canon.Lemmas.Khovanov.ColourScan.Decode

/-!
# Data of the scan of the counterexample, part 1

Stages and steps of the scan of `Knot.knightMoveDiagram`, written as numbers: data of the
steps 0 to 13 and of the stages after them.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan KhovanovB.ColourCycle

set_option maxRecDepth 20000

/-- The kept slots of step 0. -/
noncomputable def step0Kept : Store Kept :=
  (.fork (.tip (readKept 0 1 [])) (.tip (readKept 1 1 [])))

/-- The pivots of step 0. -/
noncomputable def step0Pivots : Store Pivot := (.tip (readPivot 0 0 1 1 [] []))

/-- The step that scans crossing 0. -/
noncomputable def step0 : Step where
  points := []
  cuts r := readPairs (Store.get (.fork (.tip ([])) (.tip ([]))) r)
  first r := Store.get (.fork (.tip 0) (.tip 1)) r
  origin σ := readOrigin (Store.get (.fork (.tip 0) (.tip 16)) σ)
  numSlots := 2
  kept := Store.get step0Kept
  numPivots := 0
  pivot := Store.get step0Pivots
  role σ := readRole (Store.get (.fork (.tip 0) (.tip 3)) σ)
  rowPairs r := readPairs (Store.get (.fork (.tip ([0xd0220004])) (.tip ([0x80234004]))) r)
  newPairs j := readPairs (Store.get (.fork (.tip ([0xd0220004])) (.tip ([0x80234004]))) j)
  srcPairs i := readPairs (Store.get (.tip ([])) i)

/-- The stage with 1 crossings scanned. -/
noncomputable def stage1 : Stage := readStage 1 2 1 [] [] (.fork (.tip (readGen [] 0 128
  [0x208102001010004001])) (.tip (readGen [0x4002] 1 129 [])))

/-- The kept slots of step 1. -/
noncomputable def step1Kept : Store Kept :=
  (.fork (.fork (.tip (readKept 0 1 [])) (.tip (readKept 2 1 [])))
  (.fork (.tip (readKept 1 1 [])) (.tip (readKept 3 1 []))))

/-- The pivots of step 1. -/
noncomputable def step1Pivots : Store Pivot := (.tip (readPivot 0 0 1 1 [] []))

/-- The step that scans crossing 1. -/
noncomputable def step1 : Step where
  points := []
  cuts r := readPairs (Store.get (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip
    ([])))) r)
  first r := Store.get (.fork (.fork (.tip 0) (.tip 2)) (.fork (.tip 1) (.tip 3))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.tip 0) (.tip 32)) (.fork (.tip 16) (.tip 48)))
    σ)
  numSlots := 4
  kept := Store.get step1Kept
  numPivots := 0
  pivot := Store.get step1Pivots
  role σ := readRole (Store.get (.fork (.fork (.tip 0) (.tip 6)) (.fork (.tip 3) (.tip 9))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.tip ([0xb064010d0220008])) (.tip
    ([0xb06401080234008]))) (.fork (.tip ([0x10062c10d0220008])) (.tip ([0x10062c1080234008])))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.tip ([0xb064010d0220008])) (.tip
    ([0xb06401080234008]))) (.fork (.tip ([0x10062c10d0220008])) (.tip ([0x10062c1080234008])))) j)
  srcPairs i := readPairs (Store.get (.tip ([])) i)

/-- The stage with 2 crossings scanned. -/
noncomputable def stage2 : Stage := readStage 2 4 1 [] [] (.fork (.fork (.tip (readGen [] 0 128
  [0x1040810008080040208106081010004002])) (.tip (readGen [0x4002] 1 129
  [0x1f810608101000c001]))) (.fork (.tip (readGen [0xc102] 1 129 [0x20810200101000c001]))
  (.tip (readGen [0x30404004] 2 130 []))))

/-- The kept slots of step 2. -/
noncomputable def step2Kept : Store Kept :=
  (.fork (.fork (.fork (.tip (readKept 0 1 [])) (.tip (readKept 4 1
  []))) (.fork (.tip (readKept 2 1 [])) (.tip (readKept 6 1 [])))) (.fork (.fork (.tip (readKept 1 1
  [])) (.tip (readKept 5 1 []))) (.fork (.tip (readKept 3 1 [])) (.tip (readKept 7 1 [])))))

/-- The pivots of step 2. -/
noncomputable def step2Pivots : Store Pivot := (.tip (readPivot 0 0 1 1 [] []))

/-- The step that scans crossing 2. -/
noncomputable def step2 : Step where
  points := []
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([]))
    (.tip ([])))) (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) r)
  first r := Store.get (.fork (.fork (.fork (.tip 0) (.tip 4)) (.fork (.tip 2) (.tip 6))) (.fork
    (.fork (.tip 1) (.tip 5)) (.fork (.tip 3) (.tip 7)))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.tip 0) (.tip 64)) (.fork (.tip 32) (.tip
    96))) (.fork (.fork (.tip 16) (.tip 80)) (.fork (.tip 48) (.tip 112)))) σ)
  numSlots := 8
  kept := Store.get step2Kept
  numPivots := 0
  pivot := Store.get step2Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.tip 0) (.tip 12)) (.fork (.tip 6) (.tip 18)))
    (.fork (.fork (.tip 3) (.tip 15)) (.fork (.tip 9) (.tip 21)))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.tip ([0x70a7020b064010d022000c])) (.tip
    ([0x70a7020b0640108023400c]))) (.fork (.tip ([0x70a70210062c10d022000c])) (.tip
    ([0x70a70210062c108023400c])))) (.fork (.fork (.tip ([0x1c0a1c20b064010d022000c])) (.tip
    ([0x1c0a1c20b0640108023400c]))) (.fork (.tip ([0x1c0a1c210062c10d022000c])) (.tip
    ([0x1c0a1c210062c108023400c]))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.tip ([0x70a7020b064010d022000c])) (.tip
    ([0x70a7020b0640108023400c]))) (.fork (.tip ([0x70a70210062c10d022000c])) (.tip
    ([0x70a70210062c108023400c])))) (.fork (.fork (.tip ([0x1c0a1c20b064010d022000c])) (.tip
    ([0x1c0a1c20b0640108023400c]))) (.fork (.tip ([0x1c0a1c210062c10d022000c])) (.tip
    ([0x1c0a1c210062c108023400c]))))) j)
  srcPairs i := readPairs (Store.get (.tip ([])) i)

/-- The stage with 3 crossings scanned. -/
noncomputable def stage3 : Stage :=
  readStage 3 8 1 [] [] (.fork (.fork (.fork (.tip (readGen [] 0 128
  [0x820408004040040104083040808004020810a101010004003])) (.tip (readGen [0x4002] 1 129
  [0xfc08304080800c01f810a101010014002]))) (.fork (.tip (readGen [0xc102] 1 129
  [0x10408100080800c01f810a10101000c002])) (.tip (readGen [0x30404004] 2 130
  [0x20810a10101001c001])))) (.fork (.fork (.tip (readGen [0x14202] 1 129
  [0x10408100080800a020810608101000c002])) (.tip (readGen [0x50804004] 2 130
  [0x1f810608101001c001]))) (.fork (.tip (readGen [0x5080c104] 2 130
  [0x20810200101001c001])) (.tip (readGen [0x142030404006] 3 131 [])))))

/-- The kept slots of step 3. -/
noncomputable def step3Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.tip (readKept 0 1 [])) (.tip (readKept 8
  1 []))) (.fork (.tip (readKept 4 1 [])) (.tip (readKept 12 1 [])))) (.fork (.fork (.tip (readKept
  2 1 [])) (.tip (readKept 10 1 []))) (.fork (.tip (readKept 6 1 [])) (.tip (readKept 14 1 [])))))
  (.fork (.fork (.fork (.tip (readKept 1 1 [])) (.tip (readKept 9 1 []))) (.fork (.tip (readKept 5 1
  [])) (.tip (readKept 13 1 [])))) (.fork (.fork (.tip (readKept 3 1 [])) (.tip (readKept 11 1 [])))
  (.fork (.tip (readKept 7 1 [])) (.tip (readKept 15 1 []))))))

/-- The pivots of step 3. -/
noncomputable def step3Pivots : Store Pivot := (.tip (readPivot 0 0 1 1 [] []))

/-- The step that scans crossing 3. -/
noncomputable def step3 : Step where
  points := [1, 2, 7]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.tip ([0x14386041c086])) (.tip
    ([0x14386041c086]))) (.fork (.tip ([0x14386041c086])) (.tip ([0x14386041c086])))) (.fork (.fork
    (.tip ([0x10386041c086])) (.tip ([0x10386041c086]))) (.fork (.tip ([0x10386041c086])) (.tip
    ([0x10386041c086]))))) (.fork (.fork (.fork (.tip ([0x143870418086])) (.tip ([0x143870418086])))
    (.fork (.tip ([0x143870418086])) (.tip ([0x143870418086])))) (.fork (.fork (.tip
    ([0x103870418086])) (.tip ([0x103870418086]))) (.fork (.tip ([0x103870418086])) (.tip
    ([0x103870418086])))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.tip 0) (.tip 8)) (.fork (.tip 4) (.tip 12)))
    (.fork (.fork (.tip 2) (.tip 10)) (.fork (.tip 6) (.tip 14)))) (.fork (.fork (.fork (.tip 1)
    (.tip 9)) (.fork (.tip 5) (.tip 13))) (.fork (.fork (.tip 3) (.tip 11)) (.fork (.tip 7) (.tip
    15))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.tip 0) (.tip 128)) (.fork (.tip
    64) (.tip 192))) (.fork (.fork (.tip 32) (.tip 160)) (.fork (.tip 96) (.tip 224)))) (.fork
    (.fork (.fork (.tip 16) (.tip 144)) (.fork (.tip 80) (.tip 208))) (.fork (.fork (.tip 48) (.tip
    176)) (.fork (.tip 112) (.tip 240))))) σ)
  numSlots := 16
  kept := Store.get step3Kept
  numPivots := 0
  pivot := Store.get step3Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.tip 0) (.tip 24)) (.fork (.tip 12)
    (.tip 36))) (.fork (.fork (.tip 6) (.tip 30)) (.fork (.tip 18) (.tip 42)))) (.fork (.fork (.fork
    (.tip 3) (.tip 27)) (.fork (.tip 15) (.tip 39))) (.fork (.fork (.tip 9) (.tip 33)) (.fork (.tip
    21) (.tip 45))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.tip
    ([0x10e083070a7020b064010d0220010])) (.tip ([0x10e083070a7020b06401080234010]))) (.fork (.tip
    ([0x10e083070a70210062c10d0220010])) (.tip ([0x10e083070a70210062c1080234010])))) (.fork (.fork
    (.tip ([0x10e0831c0a1c20b064010d0220010])) (.tip ([0x10e0831c0a1c20b06401080234010]))) (.fork
    (.tip ([0x10e0831c0a1c210062c10d0220010])) (.tip ([0x10e0831c0a1c210062c1080234010]))))) (.fork
    (.fork (.fork (.tip ([0x20e043070a7020b064010d0220010])) (.tip
    ([0x20e043070a7020b06401080234010]))) (.fork (.tip ([0x20e043070a70210062c10d0220010])) (.tip
    ([0x20e043070a70210062c1080234010])))) (.fork (.fork (.tip ([0x20e0431c0a1c20b064010d0220010]))
    (.tip ([0x20e0431c0a1c20b06401080234010]))) (.fork (.tip ([0x20e0431c0a1c210062c10d0220010]))
    (.tip ([0x20e0431c0a1c210062c1080234010])))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.tip ([0x4030d0a7020b062000a]))
    (.tip ([0x403080a7020b063400a]))) (.fork (.tip ([0x2c30d0a70210062000a])) (.tip
    ([0x2c3080a70210063400a])))) (.fork (.fork (.tip ([0x4031c0a3420b062000a])) (.tip
    ([0x4031c0a2020b063400a]))) (.fork (.tip ([0x2c31c0a34210062000a])) (.tip
    ([0x2c31c0a20210063400a]))))) (.fork (.fork (.fork (.tip ([0x343100a7020b062000a])) (.tip
    ([0x203100a7020b063400a]))) (.fork (.tip ([0x3430b0a70210062000a])) (.tip
    ([0x2030b0a70210063400a])))) (.fork (.fork (.tip ([0x3431c0a4020b062000a])) (.tip
    ([0x2031c0a4020b063400a]))) (.fork (.tip ([0x3431c0a2c210062000a])) (.tip
    ([0x2031c0a2c210063400a])))))) j)
  srcPairs i := readPairs (Store.get (.tip ([])) i)

/-- The stage with 4 crossings scanned. -/
noncomputable def stage4 : Stage :=
  readStage 4 16 1 [1, 2, 7] [(1, 7), (2, 6), (7, 5)] (.fork (.fork (.fork
  (.fork (.tip (readGen [] 0 128
  [0x4102140020200400820430304040040104085080808004020810c141010004004])) (.tip (readGen
  [0x14002] 1 129 [0x7e04303040400c00fc08508080801401f810c141010024003]))) (.fork (.tip
  (readGen [0x18182] 1 129 [0x8204280040400c00fc08508080800c01f810c141010014003])) (.tip
  (readGen [0x60614004] 2 130 [0x10408508080801c020810c141010034002])))) (.fork (.fork
  (.tip (readGen [0x14202] 1 129 [0x8204200040400a010408606080800c01f810c10101000c003]))
  (.tip (readGen [0x40a14004] 2 130 [0xfc08606080801c020810c10101002c002]))) (.fork (.tip
  (readGen [0x50818184] 2 130 [0x10408400080801c020810c10101001c002])) (.tip (readGen
  [0x181840a14006] 3 131 [0x1f810c10101003c001]))))) (.fork (.fork (.fork (.tip (readGen
  [0x18282] 1 129 [0x82043000404009010408506080800a020810a10101000c003])) (.tip (readGen
  [0x60a14004] 2 130 [0xfc08506080801a01f810a10101002c002]))) (.fork (.tip (readGen
  [0x50c18184] 2 130 [0x10408600080801a01f810a10101001c002])) (.tip (readGen
  [0x181830a14006] 3 131 [0x20810a10101003c001])))) (.fork (.fork (.tip (readGen
  [0x50c18204] 2 130 [0x10408600080801602081080c101001c002])) (.tip (readGen
  [0x182040a14006] 3 131 [0x1f81080c101003c001]))) (.fork (.tip (readGen [0x102850c18186] 3
  131 [0x20810c00101003c001])) (.tip (readGen [0x6060c2040a14008] 4 132 []))))))

/-- The kept slots of step 4. -/
noncomputable def step4Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.tip (readKept 0 1 [])) (.tip
  (readKept 18 1 []))) (.fork (.tip (readKept 9 1 [])) (.tip (readKept 32 1 [])))) (.fork (.fork
  (.tip (readKept 5 1 [0x1f811200101000c001])) (.tip (readKept 25 1 [0xfc0800008001]))) (.tip
  (readKept 14 1 [])))) (.fork (.fork (.fork (.tip (readKept 2 1 [])) (.tip (readKept 23 1 [])))
  (.tip (readKept 11 1 []))) (.fork (.fork (.tip (readKept 7 1 [])) (.tip (readKept 27 1 []))) (.tip
  (readKept 16 1 [0x1040800000001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 1 1 [])) (.tip
  (readKept 19 1 []))) (.fork (.tip (readKept 10 1 [])) (.tip (readKept 33 1 [])))) (.fork (.fork
  (.tip (readKept 6 1 [])) (.tip (readKept 26 1 [0x208112141010004001]))) (.tip (readKept 15 1
  [])))) (.fork (.fork (.fork (.tip (readKept 3 1 [])) (.tip (readKept 24 1 []))) (.tip (readKept 13
  1 [0x208112001010004001]))) (.fork (.fork (.tip (readKept 8 1 [])) (.tip (readKept 28 1 [])))
  (.tip (readKept 17 1 [0x20811214101000c001]))))))

/-- The pivots of step 4. -/
noncomputable def step4Pivots : Store Pivot :=
  (.fork (.fork (.tip (readPivot 4 21 1 1 [] [0x3040800050001]))
  (.tip (readPivot 12 30 1 1 [] [0x3040800074001]))) (.fork (.tip (readPivot 29 31 1 (-1) [] []))
  (.tip (readPivot 20 22 1 1 [] [0x1f810c0c1010074001]))))

/-- The step that scans crossing 4. -/
noncomputable def step4 : Step where
  points := [4, 8]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.tip ([0x1020204])) (.tip
    ([0x51020204]))) (.fork (.tip ([0x1020204])) (.tip ([0x51020204])))) (.fork (.fork (.tip
    ([0x1020204])) (.tip ([0x81020204]))) (.fork (.tip ([0x1020204])) (.tip ([0x81020204])))))
    (.fork (.fork (.fork (.tip ([0x1020204])) (.tip ([0x61020204]))) (.fork (.tip ([0x1020204]))
    (.tip ([0x61020204])))) (.fork (.fork (.tip ([0x1020204])) (.tip ([0x61020204]))) (.fork (.tip
    ([0x1020204])) (.tip ([0x61020204])))))) (.fork (.fork (.fork (.fork (.tip ([0x1024204])) (.tip
    ([0x51024204]))) (.fork (.tip ([0x1024204])) (.tip ([0x51024204])))) (.fork (.fork (.tip
    ([0x1024204])) (.tip ([0x91024204]))) (.fork (.tip ([0x1024204])) (.tip ([0x91024204])))))
    (.fork (.fork (.fork (.tip ([0x1024204])) (.tip ([0x61024204]))) (.fork (.tip ([0x1024204]))
    (.tip ([0x61024204])))) (.fork (.fork (.tip ([0x1024204])) (.tip ([0x61024204]))) (.fork (.tip
    ([0x1024204])) (.tip ([0x61024204]))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 16)) (.fork (.tip 8) (.tip
    25))) (.fork (.fork (.tip 4) (.tip 20)) (.fork (.tip 12) (.tip 29)))) (.fork (.fork (.fork (.tip
    2) (.tip 18)) (.fork (.tip 10) (.tip 27))) (.fork (.fork (.tip 6) (.tip 23)) (.fork (.tip 14)
    (.tip 32))))) (.fork (.fork (.fork (.fork (.tip 1) (.tip 17)) (.fork (.tip 9) (.tip 26))) (.fork
    (.fork (.tip 5) (.tip 22)) (.fork (.tip 13) (.tip 31)))) (.fork (.fork (.fork (.tip 3) (.tip
    19)) (.fork (.tip 11) (.tip 28))) (.fork (.fork (.tip 7) (.tip 24)) (.fork (.tip 15) (.tip
    33)))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 480))
    (.tip 256)) (.fork (.tip 128) (.tip 368))) (.fork (.fork (.tip 64) (.tip 320)) (.fork (.tip 192)
    (.tip 432)))) (.fork (.fork (.fork (.tip 32) (.tip 288)) (.fork (.tip 160) (.tip 400))) (.fork
    (.fork (.tip 96) (.tip 336)) (.fork (.tip 224) (.tip 449))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 16) (.tip 496)) (.tip 272)) (.fork (.tip 144) (.tip 384))) (.fork (.fork (.tip 80) (.tip
    321)) (.fork (.tip 208) (.tip 448)))) (.fork (.fork (.fork (.tip 48) (.tip 304)) (.fork (.tip
    176) (.tip 416))) (.fork (.fork (.tip 112) (.tip 352)) (.fork (.tip 240) (.tip 464)))))) σ)
  numSlots := 34
  kept := Store.get step4Kept
  numPivots := 4
  pivot := Store.get step4Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 72)) (.tip
    42)) (.fork (.tip 21) (.tip 57))) (.fork (.fork (.tip 1) (.tip 10)) (.fork (.tip 7) (.tip 69))))
    (.fork (.fork (.fork (.tip 6) (.tip 48)) (.fork (.tip 27) (.tip 63))) (.fork (.fork (.tip 15)
    (.tip 11)) (.fork (.tip 36) (.tip 8))))) (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip 75))
    (.tip 45)) (.fork (.tip 24) (.tip 60))) (.fork (.fork (.tip 12) (.tip 2)) (.fork (.tip 33) (.tip
    4)))) (.fork (.fork (.fork (.tip 9) (.tip 51)) (.fork (.tip 30) (.tip 66))) (.fork (.fork (.tip
    18) (.tip 54)) (.fork (.tip 39) (.tip 5)))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x84484104030d0a7020b062000e])) (.tip ([0x8448410403080a7020b063400e]))) (.fork (.tip
    ([0x84484102c30d0a70210062000e])) (.tip ([0x84484102c3080a70210063400e])))) (.fork (.fork (.tip
    ([0x84484104031c0a3420b062000e])) (.tip ([0x84484104031c0a2020b063400e]))) (.fork (.tip
    ([0x84484102c31c0a34210062000e])) (.tip ([0x84484102c31c0a20210063400e]))))) (.fork (.fork
    (.fork (.tip ([0x8448410343100a7020b062000e])) (.tip ([0x8448410203100a7020b063400e]))) (.fork
    (.tip ([0x84484103430b0a70210062000e])) (.tip ([0x84484102030b0a70210063400e])))) (.fork (.fork
    (.tip ([0x84484103431c0a4020b062000e])) (.tip ([0x84484102031c0a4020b063400e]))) (.fork (.tip
    ([0x84484103431c0a2c210062000e])) (.tip ([0x84484102031c0a2c210063400e])))))) (.fork (.fork
    (.fork (.fork (.tip ([0x104a1104030d0a7020b062000e])) (.tip ([0x104a110403080a7020b063400e])))
    (.fork (.tip ([0x104a1102c30d0a70210062000e])) (.tip ([0x104a1102c3080a70210063400e])))) (.fork
    (.fork (.tip ([0x104a1104031c0a3420b062000e])) (.tip ([0x104a1104031c0a2020b063400e]))) (.fork
    (.tip ([0x104a1102c31c0a34210062000e])) (.tip ([0x104a1102c31c0a20210063400e]))))) (.fork (.fork
    (.fork (.tip ([0x104a110343100a7020b062000e])) (.tip ([0x104a110203100a7020b063400e]))) (.fork
    (.tip ([0x104a1103430b0a70210062000e])) (.tip ([0x104a1102030b0a70210063400e])))) (.fork (.fork
    (.tip ([0x104a1103431c0a4020b062000e])) (.tip ([0x104a1102031c0a4020b063400e]))) (.fork (.tip
    ([0x104a1103431c0a2c210062000e])) (.tip ([0x104a1102031c0a2c210063400e]))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x844900c3428b067000a])) (.tip ([0x8449c0c4028b063400a]))) (.fork (.tip
    ([0x7048b0c34290068400a])) (.tip ([0x8448b0c70290063400a])))) (.fork (.fork (.tip
    ([0x344900c7028b068400a])) (.tip ([0x8448b0c70290063400a]))) (.tip ([0x8448d0c70290062c00a]))))
    (.fork (.fork (.fork (.tip ([0x8448d0c4028b067000a])) (.tip ([0x844900c7028b063400a]))) (.tip
    ([0x7048d0c2c290068400a]))) (.fork (.fork (.tip ([0x4048d0c7028b068400a])) (.tip
    ([0x8449c0c2c290063400a]))) (.tip ([0x844900c7028b063400a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x704900c3428b068400a])) (.tip ([0x704a10c4028b063400a]))) (.fork (.tip
    ([0x8448d0c2c290067000a])) (.tip ([0x2c4a10c70290063400a])))) (.fork (.fork (.tip
    ([0x8448d0c7028b064000a])) (.tip ([0x7048b0c84290063400a]))) (.tip ([0x2c48d0c70290068400a]))))
    (.fork (.fork (.fork (.tip ([0x7048d0c4028b068400a])) (.tip ([0x404a10c7028b063400a]))) (.tip
    ([0x3448b0c70290068400a]))) (.fork (.fork (.tip ([0x8448b0c34290067000a])) (.tip
    ([0x704a10c2c290063400a]))) (.tip ([0x704900c8428b063400a])))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.tip ([0x844900c7028b063400a])) (.tip
    ([0x8448b0c70290063400a]))) (.fork (.tip ([0x8448b0c70290063400a])) (.tip
    ([0x844900c7028b063400a])))) i)

/-- The stage with 5 crossings scanned. -/
noncomputable def stage5 : Stage :=
  readStage 5 26 1 [4, 8, 1, 2, 7] [(1, 7), (2, 6), (7, 5), (4, 8), (8, 0)]
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [] 0 128
  [0x41021400202007008204303040400701040860a08080040208112001010004004])) (.tip (readGen
  [0x60a14004] 2 130 [0x7e04283040401600fc0860a08080240208112181010044003]))) (.fork (.tip
  (readGen [0x60624004] 2 130 [0x8204280040401500fc0890a080801601f810c141010028003])) (.tip
  (readGen [0x60614004] 4 132 [0x208112181010064001])))) (.fork (.fork (.tip (readGen
  [0x51224004] 2 130 [0x7e044800404012010408606080801601f8112181010018003])) (.tip (readGen
  [0x60614004] 2 130 [0x4102182820200b008204485040401500fc08600080801801f811200101002c004])))
  (.tip (readGen [0x14306060c006] 3 131 [0x10408600080803001f8112001010034002])))) (.fork
  (.fork (.fork (.tip (readGen [0x18282] 1 129
  [0x410218002020080082042830404009010408500080800a01f811200101000c004])) (.tip (readGen
  [0x14002] 3 131 [0xfc08606080803001f811218101004c002]))) (.tip (readGen [0x143060624006]
  3 131 [0x10408600080802e01f8112141010034002]))) (.fork (.fork (.tip (readGen
  [0x143061224006] 3 131 [0x10408600080802602081120c1010034002])) (.tip (readGen
  [0x181830a14006] 3 131 [0x1040860a080803001f811218101005c002]))) (.tip (readGen [0x14002]
  1 129
  [0x1f810c0c101005003f021828202008007e04485040400f00fc08600080800a01f8112001010010005]))))) (.fork
  (.fork (.fork (.fork (.tip (readGen [0x24002] 1 129
  [0x41021400202007808204303040400801040890a0808008020810c14101000c004])) (.tip (readGen
  [0x243060a14006] 3 131 [0xfc08506080802e01f811214101004c002]))) (.fork (.tip (readGen
  [0x50c18184] 2 130 [0x8204300040401600fc0850008080180208112001010028003])) (.tip (readGen
  [0x243060614006] 5 133 [])))) (.fork (.fork (.tip (readGen [0x50c18004] 2 130
  [0x8204300040401201040830008080180208112001010018003])) (.tip (readGen [0x181890a14006] 3
  131 [0xfc0890a0808030020810c14101005c002]))) (.tip (readGen [0x50c181831224008] 4 132
  [0x20810c001010064001])))) (.fork (.fork (.fork (.tip (readGen [0x60a24004] 2 130
  [0x8204300040401101040850608080140208112141010018003])) (.tip (readGen [0x90c14004] 4 132
  [0x1f81120c1010064001]))) (.tip (readGen [0x181851224006] 3 131
  [0xfc0890008080300208112181010034002]))) (.fork (.fork (.tip (readGen [0x18182] 1 129
  [0x8204280040401400fc0860a080801201f8112001010020003])) (.tip (readGen [0x90c181830a14008] 4
  132 [0x208112141010064001]))) (.tip (readGen [0x90a14004] 2 130
  [0x7e04303040401501040890a080802401f810c141010044003]))))))

/-- The kept slots of step 5. -/
noncomputable def step5Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 0 1 []))
  (.tip (readKept 53 1 [0x7e040001201f8112001010008002]))) (.tip (readKept 27 1 []))) (.fork (.tip
  (readKept 11 1 [])) (.tip (readKept 39 1 [])))) (.fork (.fork (.tip (readKept 6 1 [])) (.tip
  (readKept 35 1 []))) (.fork (.tip (readKept 17 1 [0xfc0800014001])) (.tip (readKept 43 1
  [0x1040800028001]))))) (.fork (.fork (.fork (.tip (readKept 4 1 [])) (.tip (readKept 31 1 [])))
  (.fork (.tip (readKept 13 1 [0x1f81120c1010008001])) (.tip (readKept 41 1 [])))) (.fork (.fork
  (.tip (readKept 8 1 [])) (.tip (readKept 37 1 []))) (.fork (.tip (readKept 22 1
  [0x1f8114141010018001])) (.tip (readKept 49 1 [0x20811414101002c001])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readKept 2 1 [])) (.tip (readKept 56 1 [0x208114241010000001]))) (.tip
  (readKept 29 1 [0x1f8114241010008001]))) (.fork (.tip (readKept 12 1 [])) (.tip (readKept 40 1
  [0x8204000120208112001010008002])))) (.fork (.fork (.tip (readKept 7 1 [0x20810a0c1010018001]))
  (.tip (readKept 36 1 [0x20810a0c101002c001]))) (.fork (.tip (readKept 20 1
  [0x208114141010010001])) (.tip (readKept 46 1 [0xfc0800020001]))))) (.fork (.fork (.fork (.tip
  (readKept 5 1 [0x20810a0c1010010001])) (.tip (readKept 33 1 []))) (.fork (.tip (readKept 14 1
  [0x1040800004001])) (.tip (readKept 42 1 [0x2081120c1010000001])))) (.fork (.fork (.tip (readKept
  10 1 [])) (.tip (readKept 38 1 [0x20810a0c101000c001]))) (.fork (.tip (readKept 24 1
  [0x104080001c001])) (.tip (readKept 51 1 [0x1f811414101000c001])))))))

/-- The pivots of step 5. -/
noncomputable def step5Pivots : Store Pivot :=
  (.fork (.fork (.fork (.fork (.tip (readPivot 54 57 1 1 [] []))
  (.tip (readPivot 34 48 1 (-1) [] [0x302fc08000bc001]))) (.tip (readPivot 15 21 1 (-1) [] [])))
  (.fork (.fork (.tip (readPivot 25 30 1 1 [] [])) (.tip (readPivot 32 45 1 (-1) []
  [0x302fc08000b0001]))) (.tip (readPivot 18 23 1 (-1) [] [])))) (.fork (.fork (.fork (.tip
  (readPivot 1 16 1 1 [] [0x30304080003c001])) (.tip (readPivot 28 55 1 1 [0x208112001010008001]
  [0x902fc08000d8001]))) (.tip (readPivot 3 19 1 1 [] [0x303040800048001]))) (.fork (.fork (.tip
  (readPivot 47 52 1 1 [] [])) (.tip (readPivot 44 50 1 1 []
  [0x1040890a080805e01f8112001010064002]))) (.tip (readPivot 9 26 1 1 [] [0x303040800064001])))))

/-- The step that scans crossing 5. -/
noncomputable def step5 : Step where
  points := [6, 11]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x31628304]))
    (.tip ([0x31628304]))) (.fork (.tip ([0xa1628304])) (.tip ([0xa1628304])))) (.fork (.fork (.tip
    ([0x31628304])) (.tip ([0xa1628304]))) (.tip ([0x1628304])))) (.fork (.fork (.fork (.tip
    ([0x31628304])) (.tip ([0x31628304]))) (.tip ([0x51628304]))) (.fork (.fork (.tip
    ([0x31628304])) (.tip ([0x51628304]))) (.tip ([0x31628304]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x31628304])) (.tip ([0x31628304]))) (.fork (.tip ([0x51628304])) (.tip
    ([0x91628304])))) (.fork (.fork (.tip ([0x31628304])) (.tip ([0xa1628304]))) (.tip
    ([0x91628304])))) (.fork (.fork (.fork (.tip ([0x31628304])) (.tip ([0x31628304]))) (.tip
    ([0xa1628304]))) (.fork (.fork (.tip ([0xa1628304])) (.tip ([0x51628304]))) (.tip
    ([0x31628304])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3162c304])) (.tip
    ([0x3162c304]))) (.fork (.tip ([0xb162c304])) (.tip ([0xb162c304])))) (.fork (.fork (.tip
    ([0x3162c304])) (.tip ([0xb162c304]))) (.tip ([0x162c304])))) (.fork (.fork (.fork (.tip
    ([0x3162c304])) (.tip ([0x3162c304]))) (.tip ([0x5162c304]))) (.fork (.fork (.tip
    ([0x3162c304])) (.tip ([0x5162c304]))) (.tip ([0x3162c304]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x3162c304])) (.tip ([0x3162c304]))) (.fork (.tip ([0x5162c304])) (.tip
    ([0x9162c304])))) (.fork (.fork (.tip ([0x3162c304])) (.tip ([0xb162c304]))) (.tip
    ([0x9162c304])))) (.fork (.fork (.fork (.tip ([0x3162c304])) (.tip ([0x3162c304]))) (.tip
    ([0xb162c304]))) (.fork (.fork (.tip ([0xb162c304])) (.tip ([0x5162c304]))) (.tip
    ([0x3162c304]))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 35)) (.fork (.tip
    17) (.tip 53))) (.fork (.fork (.tip 8) (.tip 43)) (.tip 27))) (.fork (.fork (.fork (.tip 4)
    (.tip 39)) (.tip 22)) (.fork (.fork (.tip 12) (.tip 49)) (.tip 31)))) (.fork (.fork (.fork
    (.fork (.tip 2) (.tip 37)) (.fork (.tip 20) (.tip 56))) (.fork (.fork (.tip 10) (.tip 46)) (.tip
    29))) (.fork (.fork (.fork (.tip 6) (.tip 41)) (.tip 24)) (.fork (.fork (.tip 14) (.tip 51))
    (.tip 33))))) (.fork (.fork (.fork (.fork (.fork (.tip 1) (.tip 36)) (.fork (.tip 18) (.tip
    54))) (.fork (.fork (.tip 9) (.tip 44)) (.tip 28))) (.fork (.fork (.fork (.tip 5) (.tip 40))
    (.tip 23)) (.fork (.fork (.tip 13) (.tip 50)) (.tip 32)))) (.fork (.fork (.fork (.fork (.tip 3)
    (.tip 38)) (.fork (.tip 21) (.tip 57))) (.fork (.fork (.tip 11) (.tip 47)) (.tip 30))) (.fork
    (.fork (.fork (.tip 7) (.tip 42)) (.tip 25)) (.fork (.fork (.tip 15) (.tip 52)) (.tip 34)))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 464))
    (.fork (.tip 241) (.tip 689))) (.fork (.fork (.tip 128) (.tip 592)) (.fork (.tip 352) (.tip
    800)))) (.fork (.fork (.fork (.tip 64) (.tip 528)) (.fork (.tip 288) (.tip 752))) (.fork (.fork
    (.tip 192) (.tip 656)) (.tip 400)))) (.fork (.fork (.fork (.fork (.tip 32) (.tip 496)) (.fork
    (.tip 272) (.tip 720))) (.fork (.fork (.tip 160) (.tip 624)) (.tip 369))) (.fork (.fork (.fork
    (.tip 96) (.tip 560)) (.fork (.tip 320) (.tip 784))) (.fork (.fork (.tip 224) (.tip 672)) (.tip
    432))))) (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 480)) (.fork (.tip 256) (.tip 704)))
    (.fork (.fork (.tip 144) (.tip 608)) (.fork (.tip 368) (.tip 816)))) (.fork (.fork (.fork (.tip
    80) (.tip 544)) (.fork (.tip 304) (.tip 768))) (.fork (.fork (.tip 208) (.tip 657)) (.tip
    416)))) (.fork (.fork (.fork (.fork (.tip 48) (.tip 512)) (.fork (.tip 273) (.tip 736))) (.fork
    (.fork (.tip 176) (.tip 640)) (.tip 384))) (.fork (.fork (.fork (.tip 112) (.tip 576)) (.fork
    (.tip 336) (.tip 785))) (.fork (.fork (.tip 240) (.tip 688)) (.tip 448)))))) σ)
  numSlots := 58
  kept := Store.get step5Kept
  numPivots := 12
  pivot := Store.get step5Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 31)) (.fork
    (.tip 5) (.tip 26))) (.fork (.fork (.tip 18) (.tip 75)) (.fork (.tip 45) (.tip 99)))) (.fork
    (.fork (.fork (.tip 6) (.tip 63)) (.fork (.tip 39) (.tip 11))) (.fork (.fork (.tip 27) (.tip
    34)) (.tip 28)))) (.fork (.fork (.fork (.fork (.tip 3) (.tip 25)) (.fork (.tip 19) (.tip 35)))
    (.fork (.fork (.tip 21) (.tip 81)) (.tip 23))) (.fork (.fork (.fork (.tip 12) (.tip 69)) (.fork
    (.tip 42) (.tip 1))) (.fork (.fork (.tip 33) (.tip 87)) (.tip 8))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 4) (.tip 57)) (.fork (.tip 36) (.tip 90))) (.fork (.fork (.tip 22) (.tip 78))
    (.fork (.tip 7) (.tip 2)))) (.fork (.fork (.fork (.tip 9) (.tip 66)) (.fork (.tip 14) (.tip
    96))) (.fork (.fork (.tip 30) (.tip 32)) (.tip 51)))) (.fork (.fork (.fork (.fork (.tip 16)
    (.tip 60)) (.fork (.tip 17) (.tip 93))) (.fork (.fork (.tip 24) (.tip 84)) (.tip 48))) (.fork
    (.fork (.fork (.tip 15) (.tip 72)) (.fork (.tip 20) (.tip 29))) (.fork (.fork (.tip 13) (.tip
    10)) (.tip 54)))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3c58614844900c3428b067000e])) (.tip ([0x3c586148449c0c4028b063400e]))) (.fork (.tip
    ([0x3c586147048b0c34290068400e])) (.tip ([0x3c586148448b0c70290063400e])))) (.fork (.fork (.tip
    ([0x3c58614344900c7028b068400e])) (.tip ([0x3c586148448b0c70290063400e]))) (.tip
    ([0x3c586148448d0c70290062c00e])))) (.fork (.fork (.fork (.tip ([0x3c586148448d0c4028b067000e]))
    (.tip ([0x3c58614844900c7028b063400e]))) (.tip ([0x3c586147048d0c2c290068400e]))) (.fork (.fork
    (.tip ([0x3c586144048d0c7028b068400e])) (.tip ([0x3c586148449c0c2c290063400e]))) (.tip
    ([0x3c58614844900c7028b063400e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3c58614704900c3428b068400e])) (.tip ([0x3c58614704a10c4028b063400e]))) (.fork (.tip
    ([0x3c586148448d0c2c290067000e])) (.tip ([0x3c586142c4a10c70290063400e])))) (.fork (.fork (.tip
    ([0x3c586148448d0c7028b064000e])) (.tip ([0x3c586147048b0c84290063400e]))) (.tip
    ([0x3c586142c48d0c70290068400e])))) (.fork (.fork (.fork (.tip ([0x3c586147048d0c4028b068400e]))
    (.tip ([0x3c58614404a10c7028b063400e]))) (.tip ([0x3c586143448b0c70290068400e]))) (.fork (.fork
    (.tip ([0x3c586148448b0c34290067000e])) (.tip ([0x3c58614704a10c2c290063400e]))) (.tip
    ([0x3c58614704900c8428b063400e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1858f14844900c3428b067000e])) (.tip ([0x1858f148449c0c4028b063400e]))) (.fork (.tip
    ([0x1858f147048b0c34290068400e])) (.tip ([0x1858f148448b0c70290063400e])))) (.fork (.fork (.tip
    ([0x1858f14344900c7028b068400e])) (.tip ([0x1858f148448b0c70290063400e]))) (.tip
    ([0x1858f148448d0c70290062c00e])))) (.fork (.fork (.fork (.tip ([0x1858f148448d0c4028b067000e]))
    (.tip ([0x1858f14844900c7028b063400e]))) (.tip ([0x1858f147048d0c2c290068400e]))) (.fork (.fork
    (.tip ([0x1858f144048d0c7028b068400e])) (.tip ([0x1858f148449c0c2c290063400e]))) (.tip
    ([0x1858f14844900c7028b063400e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1858f14704900c3428b068400e])) (.tip ([0x1858f14704a10c4028b063400e]))) (.fork (.tip
    ([0x1858f148448d0c2c290067000e])) (.tip ([0x1858f142c4a10c70290063400e])))) (.fork (.fork (.tip
    ([0x1858f148448d0c7028b064000e])) (.tip ([0x1858f147048b0c84290063400e]))) (.tip
    ([0x1858f142c48d0c70290068400e])))) (.fork (.fork (.fork (.tip ([0x1858f147048d0c4028b068400e]))
    (.tip ([0x1858f14404a10c7028b063400e]))) (.tip ([0x1858f143448b0c70290068400e]))) (.fork (.fork
    (.tip ([0x1858f148448b0c34290067000e])) (.tip ([0x1858f14704a10c2c290063400e]))) (.tip
    ([0x1858f14704900c8428b063400e]))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x40521123428f067000a])) (.tip ([0x3c5211270290063400a]))) (.tip ([0x345211270290063c00a])))
    (.fork (.tip ([0x3c521127028d064000a])) (.tip ([0x40521127028f063400a])))) (.fork (.fork (.tip
    ([0x3451c124028f068400a])) (.tip ([0x70521124028f063400a]))) (.fork (.tip
    ([0x3c51c1234290068400a])) (.tip ([0x3c5211270290063400a]))))) (.fork (.fork (.fork (.tip
    ([0x34521124028f067000a])) (.tip ([0x40521127028f063400a]))) (.fork (.tip
    ([0x3c510127028d068400a])) (.tip ([0x84510127028f063400a])))) (.fork (.fork (.tip
    ([0x4050d127028f068400a])) (.tip ([0x8451c124028f063400a]))) (.fork (.tip
    ([0x3451c123c290068400a])) (.tip ([0x70521123c290063400a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x4051c123428f068400a])) (.tip ([0x8450f1270290063400a]))) (.tip
    ([0x3450f1270290068400a]))) (.fork (.tip ([0x34510127028f068400a])) (.tip
    ([0x3c5211270290063400a])))) (.fork (.fork (.tip ([0x3c51c124028d068400a])) (.tip
    ([0x3c521124029c063400a]))) (.fork (.tip ([0x34521123c290067000a])) (.tip
    ([0x3c51c1284290063400a]))))) (.fork (.fork (.fork (.tip ([0x3c521124028d067000a])) (.tip
    ([0x4051c128428f063400a]))) (.fork (.tip ([0x3c5211234290067000a])) (.tip
    ([0x3c51012702a1063400a])))) (.fork (.fork (.tip ([0x34521127028f064000a])) (.tip
    ([0x3c51c12402a1063400a]))) (.fork (.tip ([0x3c50d1270290068400a])) (.tip
    ([0x8451c123c290063400a]))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.tip ([0x3c5211270290063400a]))
    (.tip ([0x3c51c1284290063400a]))) (.tip ([0x3c5211234290067000a]))) (.fork (.fork (.tip
    ([0x3c50d1270290068400a])) (.tip ([0x3c5211270290063400a]))) (.tip ([0x3c51c1234290068400a]))))
    (.fork (.fork (.fork (.tip ([0x3c5211234290067000a])) (.tip ([0x3c5211270290063400a]))) (.tip
    ([0x3c51c1234290068400a]))) (.fork (.fork (.tip ([0x3c51c1284290063400a])) (.tip
    ([0x3c5211270290063400a]))) (.tip ([0x3c50d1270290068400a]))))) i)

/-- The stage with 6 crossings scanned. -/
noncomputable def stage6 : Stage :=
  readStage 6 34 1 [6, 11, 4, 8, 1, 2, 7] [(1, 7), (2, 6), (7, 5), (4, 8), (8,
  0), (6, 10), (11, 3)] (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [] 0 128
  [0x41021400202009008204503040400b010408a0a08080040208112001010004004])) (.tip (readGen
  [0xa0614004] 4 132 [0x208114241010084001]))) (.tip (readGen [0x1450a060c006] 3 131
  [0x10408a00080804001f8112001010044002]))) (.fork (.tip (readGen [0x141831428006] 3 131
  [0x1040830008080320208112001010028002])) (.tip (readGen [0x14002] 3 131
  [0x7e04503040402000fc08a12080803401f81140c1010064003])))) (.fork (.fork (.tip (readGen
  [0xa0a24004] 2 130 [0x4102280020200b008204283040400e01040890a080801202081140c1010014004]))
  (.tip (readGen [0xa0a14004] 2 130
  [0x3f02141820200f007e045050404018010408a12080802c02081140c1010054004]))) (.fork (.tip
  (readGen [0xa0624004] 2 130
  [0x4102140020200e807e04485040400f00fc08a0a080801c01f810a0c1010014004])) (.tip (readGen
  [0xa0614004] 2 130
  [0x3c020811214101007403f02141820200a807e04500040401000fc08900080801e01f8106001010020006,
  0x10408a0a08080]))))) (.fork (.fork (.fork (.tip (readGen [0x28282] 1 129
  [0x208114001010050041021418202006808204280040400700fc08900080800801f81140c101000c005])) (.tip
  (readGen [0x14002] 1 129
  [0x1f81140c101007003f02282820200a007e04485040401300fc08a00080800e01f8112001010018005]))) (.fork
  (.tip (readGen [0x5060c50a1224008] 4 132 [0x20810600101006c001])) (.tip (readGen
  [0xa1214004] 4 132 [0xfc08906080804202081140c101006c002])))) (.fork (.fork (.tip (readGen
  [0x51224004] 2 130 [0x7e044800404018010408a06080801e01f8114241010024003])) (.tip (readGen
  [0x2450a0a14006] 3 131 [0x7e04283040401f00fc0890a080803401f81140c101005c003]))) (.fork (.tip
  (readGen [0x1450a0624006] 3 131 [0x10408a00080803e01f8112141010044002])) (.tip
  (readGen [0x281830a14006] 3 131 [0x10408a0a080804001f811424101007c002])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0x24002] 1 129
  [0x41021400202009808204503040400c01040890a080800c0208114141010010004])) (.tip (readGen
  [0x2450a0614006] 5 133 []))) (.tip (readGen [0x514281831224008] 4 132
  [0x208114001010084001]))) (.fork (.tip (readGen [0x1450a1224006] 3 131
  [0x8204500040401a010408906080802201f81140c1010028003])) (.tip (readGen [0xa0614004] 4 132
  [0x1f81120c101006c001])))) (.fork (.fork (.tip (readGen [0x282850624006] 3 131
  [0x10408300080802e0208112141010028002])) (.tip (readGen [0xc50a0a14006] 3 131
  [0xfc08506080803202081120c101005c002]))) (.fork (.tip (readGen [0x51428184] 2 130
  [0x8204500040401e00fc0850008080200208112001010038003])) (.tip (readGen [0x281890a14006] 3
  131 [0x3f022428202010008204505040401f00fc0890a0808032020810a0c101005c004]))))) (.fork (.fork
  (.fork (.tip (readGen [0xa0a14184] 2 130
  [0x82041800404015010408500080801001f8112001010014003])) (.tip (readGen [0x90a14004] 2 130
  [0x7e04503040401d01040890a080803001f8114141010058003]))) (.fork (.tip (readGen [0x28182] 1
  129 [0x4102140020200e007e04505040400d00fc089000808018020810a0c101000c004])) (.tip
  (readGen [0x284890614006] 5 133 [])))) (.fork (.fork (.tip (readGen [0x51428004] 2
  130 [0x4102280020200c0082041800404010010408900080801202081140c1010020004])) (.tip
  (readGen [0x9060c50a0a14008] 4 132 [0x1f811214101006c001]))) (.fork (.tip (readGen
  [0x281851224006] 3 131 [0x3f022400202010007e044800404019010408a12080802201f81120c1010028004]))
  (.tip (readGen [0x914281830a14008] 4 132 [0x208112141010084001])))))))

/-- The kept slots of step 6. -/
noncomputable def step6Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 0 1 []))
  (.tip (readKept 59 1 []))) (.tip (readKept 37 1 [0x7e0400010020811200101000c002]))) (.fork (.fork
  (.tip (readKept 21 1 [0xfc0800024001])) (.tip (readKept 68 1 [0x20811800101001c001]))) (.tip
  (readKept 51 1 [])))) (.fork (.fork (.fork (.tip (readKept 9 1 [0xfc0800010001])) (.tip (readKept
  64 1 []))) (.tip (readKept 47 1 []))) (.fork (.tip (readKept 28 1 [])) (.tip (readKept 55 1
  []))))) (.fork (.fork (.fork (.fork (.tip (readKept 4 1 [0x1040800004001])) (.tip (readKept 62 1
  []))) (.tip (readKept 45 1 [0x1040800030001]))) (.fork (.fork (.tip (readKept 25 1 [])) (.tip
  (readKept 72 1 [0x1f811800101000c001]))) (.tip (readKept 53 1
  [0x1040890a080800a020810a0c1010008002])))) (.fork (.fork (.fork (.tip (readKept 14 1 [])) (.tip
  (readKept 66 1 []))) (.tip (readKept 49 1 [0x20810a0c101001c001]))) (.fork (.tip (readKept 30 1
  [0x8204283040400d01040800018002])) (.tip (readKept 57 1
  [0x10408900080800a020810600101000c002])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 2
  1 [])) (.tip (readKept 60 1 [0x1f8118001010014001]))) (.tip (readKept 44 1 []))) (.fork (.fork
  (.tip (readKept 24 1 [])) (.tip (readKept 70 1 [0x1f8118001010008001]))) (.tip (readKept 52 1
  [])))) (.fork (.fork (.fork (.tip (readKept 12 1 [0x2081180c1010038001])) (.tip (readKept 65 1
  [0x41020c00202007807e040001601f810a00101001c003]))) (.tip (readKept 48 1 []))) (.fork (.tip
  (readKept 29 1 [0x8204283040400e00fc0800028002])) (.tip (readKept 56 1 []))))) (.fork (.fork
  (.fork (.fork (.tip (readKept 7 1 [0x2081180c1010034001])) (.tip (readKept 63 1 []))) (.tip
  (readKept 46 1 []))) (.fork (.fork (.tip (readKept 26 1 [])) (.tip (readKept 74 1
  [0x208118001010000001]))) (.tip (readKept 54 1 [])))) (.fork (.fork (.fork (.tip (readKept 19 1
  [0x2081180c101003c001])) (.tip (readKept 67 1 [0x1040890a080800601f810a001010008002]))) (.tip
  (readKept 50 1 []))) (.fork (.tip (readKept 36 1 [])) (.tip (readKept 58 1 [])))))))

/-- The pivots of step 6. -/
noncomputable def step6Pivots : Store Pivot :=
  (.fork (.fork (.fork (.fork (.tip (readPivot 42 75 1 1 [] []))
  (.tip (readPivot 41 43 1 1 [] [0xc030408000a8001]))) (.fork (.tip (readPivot 3 11 1 1 []
  [0x503040800028001])) (.tip (readPivot 16 18 1 1 [] [0xc03040800044001])))) (.fork (.fork (.tip
  (readPivot 34 71 1 1 [] [])) (.tip (readPivot 33 35 1 (-1) [] [0xc02fc0800088001]))) (.fork (.tip
  (readPivot 27 32 1 (-1) [] [0x502fc080007c001])) (.tip (readPivot 10 13 1 1 []
  [0x1040850608080440208112141010058002]))))) (.fork (.fork (.fork (.tip (readPivot 1 6 1 1 []
  [0x503040800014001])) (.tip (readPivot 15 23 1 (-1) [] [0x902fc0800058001]))) (.fork (.tip
  (readPivot 22 61 1 1 [] [])) (.tip (readPivot 5 8 1 (-1) []
  [0x8204283040401f010408500080802201f8112001010028003])))) (.fork (.fork (.tip (readPivot 39 73 1 1
  [] [])) (.tip (readPivot 38 40 1 (-1) [] [0xc02fc080009c001]))) (.fork (.tip (readPivot 31 69 1 1
  [] [])) (.tip (readPivot 17 20 1 1 [] [0x10408300080804e0208112001010058002]))))))

/-- The step that scans crossing 6. -/
noncomputable def step6 : Step where
  points := [10, 13]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x51a30504])) (.tip ([0x1a30504]))) (.tip ([0xc1a30504]))) (.fork (.tip ([0x31a30504])) (.tip
    ([0x1a30504])))) (.fork (.fork (.tip ([0xc1a30504])) (.tip ([0x1a30504]))) (.fork (.tip
    ([0x51a30504])) (.tip ([0x1a30504]))))) (.fork (.fork (.fork (.tip ([0xc1a30504])) (.tip
    ([0x1a30504]))) (.fork (.tip ([0x31a30504])) (.tip ([0x1a30504])))) (.fork (.fork (.tip
    ([0x91a30504])) (.tip ([0x1a30504]))) (.fork (.tip ([0xc1a30504])) (.tip ([0x1a30504]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x51a30504])) (.tip ([0x1a30504]))) (.tip
    ([0xc1a30504]))) (.fork (.tip ([0xc1a30504])) (.tip ([0x1a30504])))) (.fork (.fork (.tip
    ([0x31a30504])) (.tip ([0x1a30504]))) (.fork (.tip ([0xc1a30504])) (.tip ([0x1a30504])))))
    (.fork (.fork (.fork (.tip ([0x31a30504])) (.tip ([0x1a30504]))) (.fork (.tip ([0x51a30504]))
    (.tip ([0x1a30504])))) (.fork (.fork (.tip ([0xc1a30504])) (.tip ([0x1a30504]))) (.fork (.tip
    ([0x91a30504])) (.tip ([0x1a30504]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x51a34504])) (.tip ([0x1a34504]))) (.tip ([0xd1a34504]))) (.fork (.tip ([0x31a34504])) (.tip
    ([0x1a34504])))) (.fork (.fork (.tip ([0xd1a34504])) (.tip ([0x1a34504]))) (.fork (.tip
    ([0x51a34504])) (.tip ([0x1a34504]))))) (.fork (.fork (.fork (.tip ([0xd1a34504])) (.tip
    ([0x1a34504]))) (.fork (.tip ([0x31a34504])) (.tip ([0x1a34504])))) (.fork (.fork (.tip
    ([0x91a34504])) (.tip ([0x1a34504]))) (.fork (.tip ([0xd1a34504])) (.tip ([0x1a34504]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x51a34504])) (.tip ([0x1a34504]))) (.tip
    ([0xd1a34504]))) (.fork (.tip ([0xd1a34504])) (.tip ([0x1a34504])))) (.fork (.fork (.tip
    ([0x31a34504])) (.tip ([0x1a34504]))) (.fork (.tip ([0xd1a34504])) (.tip ([0x1a34504])))))
    (.fork (.fork (.fork (.tip ([0x31a34504])) (.tip ([0x1a34504]))) (.fork (.tip ([0x51a34504]))
    (.tip ([0x1a34504])))) (.fork (.fork (.tip ([0xd1a34504])) (.tip ([0x1a34504]))) (.fork (.tip
    ([0x91a34504])) (.tip ([0x1a34504])))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 72)) (.tip
    38)) (.fork (.tip 19) (.tip 56))) (.fork (.fork (.tip 9) (.tip 48)) (.fork (.tip 28) (.tip
    64)))) (.fork (.fork (.fork (.tip 4) (.tip 44)) (.fork (.tip 24) (.tip 60))) (.fork (.fork (.tip
    14) (.tip 52)) (.fork (.tip 33) (.tip 68))))) (.fork (.fork (.fork (.fork (.fork (.tip 2) (.tip
    74)) (.tip 41)) (.fork (.tip 21) (.tip 58))) (.fork (.fork (.tip 12) (.tip 50)) (.fork (.tip 30)
    (.tip 66)))) (.fork (.fork (.fork (.tip 7) (.tip 46)) (.fork (.tip 26) (.tip 62))) (.fork (.fork
    (.tip 16) (.tip 54)) (.fork (.tip 36) (.tip 70)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 1) (.tip 73)) (.tip 39)) (.fork (.tip 20) (.tip 57))) (.fork (.fork (.tip 10) (.tip 49))
    (.fork (.tip 29) (.tip 65)))) (.fork (.fork (.fork (.tip 5) (.tip 45)) (.fork (.tip 25) (.tip
    61))) (.fork (.fork (.tip 15) (.tip 53)) (.fork (.tip 34) (.tip 69))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 3) (.tip 75)) (.tip 42)) (.fork (.tip 22) (.tip 59))) (.fork (.fork (.tip
    13) (.tip 51)) (.fork (.tip 31) (.tip 67)))) (.fork (.fork (.fork (.tip 8) (.tip 47)) (.fork
    (.tip 27) (.tip 63))) (.fork (.fork (.tip 17) (.tip 55)) (.fork (.tip 37) (.tip 71))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip
    896)) (.tip 433)) (.fork (.tip 224) (.tip 640))) (.fork (.fork (.fork (.tip 112) (.tip 1024))
    (.tip 529)) (.fork (.tip 320) (.tip 768)))) (.fork (.fork (.fork (.fork (.tip 64) (.tip 960))
    (.tip 480)) (.fork (.tip 272) (.tip 704))) (.fork (.fork (.tip 160) (.tip 576)) (.fork (.tip
    384) (.tip 832))))) (.fork (.fork (.fork (.fork (.fork (.tip 32) (.tip 928)) (.tip 464)) (.fork
    (.tip 241) (.tip 672))) (.fork (.fork (.fork (.tip 144) (.tip 1056)) (.tip 560)) (.fork (.tip
    352) (.tip 800)))) (.fork (.fork (.fork (.fork (.tip 81) (.tip 992)) (.tip 512)) (.fork (.tip
    304) (.tip 736))) (.fork (.fork (.tip 192) (.tip 608)) (.fork (.tip 416) (.tip 864)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 912)) (.tip 448)) (.fork (.tip 240) (.tip
    656))) (.fork (.fork (.fork (.tip 128) (.tip 1040)) (.tip 544)) (.fork (.tip 336) (.tip 784))))
    (.fork (.fork (.fork (.fork (.tip 80) (.tip 976)) (.tip 496)) (.fork (.tip 288) (.tip 720)))
    (.fork (.fork (.tip 176) (.tip 592)) (.fork (.tip 400) (.tip 848))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 48) (.tip 944)) (.tip 465)) (.fork (.tip 256) (.tip 688))) (.fork (.fork
    (.fork (.tip 145) (.tip 1072)) (.tip 561)) (.fork (.tip 368) (.tip 816)))) (.fork (.fork (.fork
    (.fork (.tip 96) (.tip 1008)) (.tip 528)) (.fork (.tip 305) (.tip 752))) (.fork (.fork (.tip
    208) (.tip 624)) (.fork (.tip 432) (.tip 880))))))) σ)
  numSlots := 76
  kept := Store.get step6Kept
  numPivots := 16
  pivot := Store.get step6Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip
    108)) (.tip 20)) (.fork (.tip 37) (.tip 63))) (.fork (.fork (.fork (.tip 41) (.tip 126)) (.tip
    35)) (.fork (.tip 27) (.tip 87)))) (.fork (.fork (.fork (.fork (.tip 6) (.tip 120)) (.tip 45))
    (.fork (.tip 47) (.tip 75))) (.fork (.fork (.tip 15) (.tip 51)) (.fork (.tip 36) (.tip 99)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip 114)) (.tip 7)) (.fork (.tip 38) (.tip 69)))
    (.fork (.fork (.fork (.tip 43) (.tip 129)) (.tip 1)) (.fork (.tip 33) (.tip 93)))) (.fork (.fork
    (.fork (.fork (.tip 5) (.tip 123)) (.tip 34)) (.fork (.tip 16) (.tip 81))) (.fork (.fork (.tip
    18) (.tip 57)) (.fork (.tip 42) (.tip 102)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    4) (.tip 111)) (.tip 31)) (.fork (.tip 46) (.tip 66))) (.fork (.fork (.fork (.tip 12) (.tip 11))
    (.tip 25)) (.fork (.tip 30) (.tip 90)))) (.fork (.fork (.fork (.fork (.tip 40) (.tip 23)) (.tip
    48)) (.fork (.tip 24) (.tip 78))) (.fork (.fork (.tip 44) (.tip 54)) (.fork (.tip 39) (.tip
    17))))) (.fork (.fork (.fork (.fork (.fork (.tip 13) (.tip 117)) (.tip 32)) (.fork (.tip 21)
    (.tip 72))) (.fork (.fork (.fork (.tip 14) (.tip 2)) (.tip 26)) (.fork (.tip 19) (.tip 96))))
    (.fork (.fork (.fork (.fork (.tip 9) (.tip 8)) (.tip 10)) (.fork (.tip 29) (.tip 84))) (.fork
    (.fork (.tip 28) (.tip 60)) (.fork (.tip 22) (.tip 105))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x9c68a1840521123428f067000e])) (.tip ([0x9c68a183c5211270290063400e]))) (.tip
    ([0x9c68a18345211270290063c00e]))) (.fork (.tip ([0x9c68a183c521127028d064000e])) (.tip
    ([0x9c68a1840521127028f063400e])))) (.fork (.fork (.tip ([0x9c68a183451c124028f068400e])) (.tip
    ([0x9c68a1870521124028f063400e]))) (.fork (.tip ([0x9c68a183c51c1234290068400e])) (.tip
    ([0x9c68a183c5211270290063400e]))))) (.fork (.fork (.fork (.tip
    ([0x9c68a1834521124028f067000e])) (.tip ([0x9c68a1840521127028f063400e]))) (.fork (.tip
    ([0x9c68a183c510127028d068400e])) (.tip ([0x9c68a1884510127028f063400e])))) (.fork (.fork (.tip
    ([0x9c68a184050d127028f068400e])) (.tip ([0x9c68a188451c124028f063400e]))) (.fork (.tip
    ([0x9c68a183451c123c290068400e])) (.tip ([0x9c68a1870521123c290063400e])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x9c68a184051c123428f068400e])) (.tip
    ([0x9c68a188450f1270290063400e]))) (.tip ([0x9c68a183450f1270290068400e]))) (.fork (.tip
    ([0x9c68a1834510127028f068400e])) (.tip ([0x9c68a183c5211270290063400e])))) (.fork (.fork (.tip
    ([0x9c68a183c51c124028d068400e])) (.tip ([0x9c68a183c521124029c063400e]))) (.fork (.tip
    ([0x9c68a1834521123c290067000e])) (.tip ([0x9c68a183c51c1284290063400e]))))) (.fork (.fork
    (.fork (.tip ([0x9c68a183c521124028d067000e])) (.tip ([0x9c68a184051c128428f063400e]))) (.fork
    (.tip ([0x9c68a183c5211234290067000e])) (.tip ([0x9c68a183c51012702a1063400e])))) (.fork (.fork
    (.tip ([0x9c68a1834521127028f064000e])) (.tip ([0x9c68a183c51c12402a1063400e]))) (.fork (.tip
    ([0x9c68a183c50d1270290068400e])) (.tip ([0x9c68a188451c123c290063400e]))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x286a71840521123428f067000e])) (.tip
    ([0x286a7183c5211270290063400e]))) (.tip ([0x286a718345211270290063c00e]))) (.fork (.tip
    ([0x286a7183c521127028d064000e])) (.tip ([0x286a71840521127028f063400e])))) (.fork (.fork (.tip
    ([0x286a7183451c124028f068400e])) (.tip ([0x286a71870521124028f063400e]))) (.fork (.tip
    ([0x286a7183c51c1234290068400e])) (.tip ([0x286a7183c5211270290063400e]))))) (.fork (.fork
    (.fork (.tip ([0x286a71834521124028f067000e])) (.tip ([0x286a71840521127028f063400e]))) (.fork
    (.tip ([0x286a7183c510127028d068400e])) (.tip ([0x286a71884510127028f063400e])))) (.fork (.fork
    (.tip ([0x286a7184050d127028f068400e])) (.tip ([0x286a7188451c124028f063400e]))) (.fork (.tip
    ([0x286a7183451c123c290068400e])) (.tip ([0x286a71870521123c290063400e])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x286a7184051c123428f068400e])) (.tip
    ([0x286a7188450f1270290063400e]))) (.tip ([0x286a7183450f1270290068400e]))) (.fork (.tip
    ([0x286a71834510127028f068400e])) (.tip ([0x286a7183c5211270290063400e])))) (.fork (.fork (.tip
    ([0x286a7183c51c124028d068400e])) (.tip ([0x286a7183c521124029c063400e]))) (.fork (.tip
    ([0x286a71834521123c290067000e])) (.tip ([0x286a7183c51c1284290063400e]))))) (.fork (.fork
    (.fork (.tip ([0x286a7183c521124028d067000e])) (.tip ([0x286a7184051c128428f063400e]))) (.fork
    (.tip ([0x286a7183c5211234290067000e])) (.tip ([0x286a7183c51012702a1063400e])))) (.fork (.fork
    (.tip ([0x286a71834521127028f064000e])) (.tip ([0x286a7183c51c12402a1063400e]))) (.fork (.tip
    ([0x286a7183c50d1270290068400e])) (.tip ([0x286a7188451c123c290063400e])))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x40621129c28f067000a])) (.tip ([0x9c6211270290063c00a]))) (.tip ([0x9c60f1270290068400a])))
    (.fork (.fork (.tip ([0x9c610127028f068400a])) (.tip ([0x70621123c290069c00a]))) (.tip
    ([0x9c621124029c063c00a])))) (.fork (.fork (.fork (.tip ([0x9c61c124028f068400a])) (.tip
    ([0x3c6211270290069c00a]))) (.tip ([0x9c61c128428f064000a]))) (.fork (.tip
    ([0x3c61c129c290068400a])) (.tip ([0x9c61c12402a1063c00a]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x9c621124028f067000a])) (.tip ([0x3c61012702a1069c00a]))) (.tip ([0x9c621127028f064000a])))
    (.fork (.fork (.tip ([0x9c610127028f068400a])) (.tip ([0x3c6211270290069c00a]))) (.tip
    ([0x9c61c124028f068400a])))) (.fork (.fork (.fork (.tip ([0x40627127028f068400a])) (.tip
    ([0x3c61c1284290069c00a]))) (.tip ([0x9c621124028f067000a]))) (.fork (.tip
    ([0x9c621123c290067000a])) (.tip ([0x9c621127028f064000a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x4061c129c28f068400a])) (.tip ([0x84610127028f069c00a]))) (.tip
    ([0x40621127028f069c00a]))) (.fork (.fork (.tip ([0x3c61012702a7068400a])) (.tip
    ([0x8461c123c290069c00a]))) (.tip ([0x8461c124028f069c00a])))) (.fork (.fork (.fork (.tip
    ([0x3c61c12402a7068400a])) (.tip ([0x9c6211270290063c00a]))) (.tip ([0x70621124028f069c00a])))
    (.fork (.tip ([0x9c61c123c290068400a])) (.tip ([0x40621127028f069c00a]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3c62112402a7067000a])) (.tip ([0x9c61012702a1063c00a]))) (.tip
    ([0x4061c128428f069c00a]))) (.fork (.fork (.tip ([0x3c621129c290067000a])) (.tip
    ([0x8460f1270290069c00a]))) (.tip ([0x3c61c12402a1069c00a])))) (.fork (.fork (.fork (.tip
    ([0x3c62112702a7064000a])) (.tip ([0x9c61c1284290063c00a]))) (.tip ([0x3c621124029c069c00a])))
    (.fork (.tip ([0x3c6271270290068400a])) (.tip ([0x3c6211270290069c00a]))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.tip ([0x9c60f1270290068400a]))
    (.tip ([0x9c60f1270290068400a]))) (.fork (.tip ([0x9c61c124028f068400a])) (.tip
    ([0x9c621127028f064000a])))) (.fork (.fork (.tip ([0x9c61c123c290068400a])) (.tip
    ([0x9c61c123c290068400a]))) (.fork (.tip ([0x9c621123c290067000a])) (.tip
    ([0x9c61c124028f068400a]))))) (.fork (.fork (.fork (.tip ([0x9c621124028f067000a])) (.tip
    ([0x9c610127028f068400a]))) (.fork (.tip ([0x9c610127028f068400a])) (.tip
    ([0x9c621124028f067000a])))) (.fork (.fork (.tip ([0x9c6211270290063c00a])) (.tip
    ([0x9c6211270290063c00a]))) (.fork (.tip ([0x9c621123c290067000a])) (.tip
    ([0x9c621127028f064000a])))))) i)

/-- The stage with 7 crossings scanned. -/
noncomputable def stage7 : Stage :=
  readStage 7 44 1 [10, 13, 6, 11, 4, 8, 1, 2, 7] [(1, 7), (2, 6), (7, 5), (4,
  8), (8, 0), (6, 10), (11, 3), (10, 12), (13, 5)] (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [] 0 128 [0x41021400202008808204603040400b010408c0a08080040208112001010004004]))
  (.tip (readGen [0x1460c060c006] 5 133 [0x1f81120c101008c001]))) (.tip (readGen
  [0x518301831224008] 4 132 [0x7e04600040402b00fc08900080804001f81120c1010028003]))) (.fork
  (.fork (.tip (readGen [0x1460c1224006] 3 131
  [0x41023000202010808204480040401e00fc08906080802001f81180c1010024004])) (.tip (readGen
  [0x301830a14006] 3 131 [0x10408c0a080805401f81182410100a4002]))) (.tip (readGen
  [0xc0a0c004] 4 132 [0xfc08506080804002081120c1010070002])))) (.fork (.fork (.fork (.tip
  (readGen [0xc0a24004] 2 130
  [0x20811800101006403f02140020200a007e04283040400d01040890a080801002081180c1010014005])) (.tip
  (readGen [0xc0614004] 2 130
  [0x500208112141010098041023000202012807e04283040401700fc08900080801e01f810600101001c006,
  0x10408c0a08080]))) (.tip (readGen [0x242851830006] 3 131
  [0x7e04180040402701040890a080803c01f810a001010068003]))) (.fork (.tip (readGen [0xc0624004]
  2 130 [0x41021400202013007e04485040400f010408c0a080801a01f810a0c1010014004])) (.tip
  (readGen [0x30289060c006] 5 133 [0x1f811214101008c001]))))) (.fork (.fork (.fork (.fork
  (.tip (readGen [0x30282] 1 129
  [0x208118001010054041021400202009008204283040400e00fc08900080800801f81180c101000c005])) (.tip
  (readGen [0x304890614006] 5 133 [0x1f811800101008c001]))) (.tip (readGen
  [0x51830004] 2 130
  [0x4a020811800101007403f02140020200b007e044850404014010408900080801002081180c101001c006,
  0xfc0830008080]))) (.fork (.fork (.tip (readGen [0x1460c1224006] 5 133
  [0x20810600101008c001])) (.tip (readGen [0xc0614004] 4 132 [0x2081182410100ac001])))
  (.tip (readGen [0xc0a24004] 4 132 [0xfc08300080803801f8112141010028002])))) (.fork (.fork
  (.fork (.tip (readGen [0x51224004] 2 130
  [0x7e04480040401d010408c06080801e01f8118241010020003])) (.tip (readGen [0x301890a14006] 3
  131 [0x1f81121410100a8041023028202014807e04600040402700fc0890a080803e020810a0c101006c005])))
  (.tip (readGen [0x30282] 3 131 [0x7e04280040401e01040890008080340208106001010060003])))
  (.fork (.tip (readGen [0x51830184] 2 130
  [0x410230002020140082042800404025010408506080802c01f8112001010034004])) (.tip (readGen
  [0x51830004] 4 132 [0xfc08300080804001f8112001010028002])))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readGen [0x24002] 1 129
  [0x41021400202009808204603040400c01040890a080800c0208118141010010004])) (.tip (readGen
  [0xc1214004] 4 132 [0x7e04483040402b010408c0608080440208118001010028003]))) (.tip
  (readGen [0x14002] 1 129
  [0x1f81180c101009003f02302820200a807e04485040401300fc08c00080802401f8112001010018005]))) (.fork
  (.fork (.tip (readGen [0x5060c60c1224008] 4 132 [0x10408300080804402081180c1010028002]))
  (.tip (readGen [0x918301830a14008] 4 132 [0x2081121410100ac001]))) (.tip (readGen
  [0x2460c0a14006] 3 131
  [0x3f021418202014807e04485040402100fc08c06080803601f8118001010068004])))) (.fork (.fork (.fork
  (.tip (readGen [0x302850624006] 3 131
  [0x8204180040401b010408c0608080340208112141010024003])) (.tip (readGen [0x1460c060c006] 3
  131 [0x1f81180010100a8041022428202013808204180040401e00fc08506080803001f8112001010040005])))
  (.tip (readGen [0xc0a14004] 2 130
  [0x1f810a0c10100a003f02302820200e8082046090404019010408c06080802e0208118001010058005]))) (.fork
  (.tip (readGen [0x1460c0624006] 3 131
  [0x3f0230002020148082042800404027010408506080803401f8112141010040004])) (.tip (readGen
  [0x14002] 3 131 [0x3f023018202015007e04609040402100fc08c06080803e01f8118001010078004])))))
  (.fork (.fork (.fork (.fork (.tip (readGen [0xc0a14184] 2 130
  [0x41020c0020200b8082046030404016010408500080800e01f8112001010014004])) (.tip (readGen
  [0x51830489060c008] 6 134 []))) (.tip (readGen [0x90a14004] 2 130
  [0x3f023018202013008204485040401d00fc08c0a08080320208118001010050004]))) (.fork (.fork (.tip
  (readGen [0x30182] 1 129
  [0x41021400202012007e04605040400e00fc089000808018020810a0c101000c004])) (.tip (readGen
  [0x2460c0614006] 5 133 []))) (.tip (readGen [0x9060c60c0a14008] 4 132
  [0xfc0890a08080440208118001010070002])))) (.fork (.fork (.fork (.tip (readGen
  [0x141831830006] 3 131 [0x8204180040401f010408c06080803c0208112001010024003])) (.tip
  (readGen [0x90a1460c060c008] 4 132 [0xfc0890a0808040020810a0c1010070002]))) (.tip
  (readGen [0xc60c0a14006] 3 131 [0x7e04283040401f010408906080803601f8118001010060003])))
  (.fork (.tip (readGen [0x301851224006] 3 131
  [0x3f022400202015007e04480040401f00fc08c12080802001f81120c1010024004])) (.tip (readGen
  [0xc0614004] 4 132 [0xfc0890608080440208118001010080002])))))))

/-- The kept slots of step 7. -/
noncomputable def step7Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 0 1 []))
  (.tip (readKept 69 1 [0x1f811c0c1010058001]))) (.tip (readKept 41 1 []))) (.fork (.fork (.tip
  (readKept 20 1 [0x3f02241820200c007e04480040401601040800044003])) (.tip (readKept 91 1
  [0x20811c00101006c001]))) (.tip (readKept 51 1 [0x20811c0c101005c001])))) (.fork (.fork (.fork
  (.tip (readKept 9 1 [])) (.tip (readKept 81 1 [0x20811c001010000001]))) (.tip (readKept 47 1 [])))
  (.fork (.fork (.tip (readKept 32 1 [0x20811c141010048001])) (.tip (readKept 97 1
  [0xfc0800034001]))) (.tip (readKept 60 1 [0x1f811c0c101003c001]))))) (.fork (.fork (.fork (.fork
  (.tip (readKept 4 1 [])) (.tip (readKept 76 1 []))) (.tip (readKept 44 1
  [0x41020c0020200d008204280040401701040800040003]))) (.fork (.fork (.tip (readKept 26 1
  [0x1040800008001])) (.tip (readKept 95 1 []))) (.tip (readKept 58 1 [])))) (.fork (.fork (.fork
  (.tip (readKept 14 1 [])) (.tip (readKept 86 1 [0x20811c001010068001]))) (.tip (readKept 49 1
  []))) (.fork (.tip (readKept 36 1 [0x1040800024001])) (.tip (readKept 67 1 [])))))) (.fork (.fork
  (.fork (.fork (.fork (.tip (readKept 2 1 [])) (.tip (readKept 74 1 [0x20811c001010014001]))) (.tip
  (readKept 43 1 []))) (.fork (.fork (.tip (readKept 24 1 [0x20811c0c1010010001])) (.tip (readKept
  93 1 []))) (.tip (readKept 56 1 [0x20811c00101001c001])))) (.fork (.fork (.fork (.tip (readKept 10
  1 [0x8204283040401201040800038002])) (.tip (readKept 83 1 [0x1040800030001]))) (.tip (readKept 48
  1 [0x7e04180040401b00fc0890a080802c020810a00101003c003]))) (.fork (.fork (.tip (readKept 34 1
  [0x20811c141010028001])) (.tip (readKept 100 1 [0x20811c241010004001]))) (.tip (readKept 65 1
  [0x20811c00101000c001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 6 1
  [0x820400016020810a0c1010028002])) (.tip (readKept 77 1
  [0x41020000800fc08300080800802081120c1010004003]))) (.tip (readKept 45 1 []))) (.fork (.fork (.tip
  (readKept 29 1 [0xfc0800018001])) (.tip (readKept 96 1 [0x1f8112141010004001]))) (.tip (readKept
  59 1 [0x82040002a020810600101003c002])))) (.fork (.fork (.fork (.tip (readKept 19 1 [])) (.tip
  (readKept 88 1 [0xfc080004c001]))) (.tip (readKept 50 1 [0x7e04180040401701040800050002]))) (.fork
  (.tip (readKept 39 1 [0x20811c241010060001])) (.tip (readKept 68 1
  [0x20810000c808204180040401601040800034003])))))))

/-- The pivots of step 7. -/
noncomputable def step7Pivots : Store Pivot :=
  (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 79 82 1 (-1) []
  [])) (.tip (readPivot 16 18 1 (-1) [] [0xe02fc0800044001]))) (.fork (.tip (readPivot 78 80 1 (-1)
  [] [0xe02fc080013c001])) (.tip (readPivot 37 40 1 (-1) []
  [0xfc0890008080c401f81120c1010058002])))) (.fork (.fork (.tip (readPivot 22 25 1 1 [] [])) (.tip
  (readPivot 53 55 1 (-1) [] [0xe02fc08000d8001]))) (.tip (readPivot 42 85 1 (-1) []
  [0x302fc0800150001])))) (.fork (.fork (.fork (.tip (readPivot 1 28 1 1 [] [0x30304080006c001]))
  (.tip (readPivot 30 33 1 1 [] [0xfc0890a080804a01f810a0c1010030002]))) (.fork (.tip (readPivot 27
  35 1 (-1) [] [0x1f8112001010078001])) (.tip (readPivot 84 87 1 1 []
  [0x4102242820202c807e04283040403600fc08900080804a01f8106001010044004])))) (.fork (.fork (.tip
  (readPivot 3 31 1 1 [] [0x303040800078001])) (.tip (readPivot 17 70 1 1 []
  [0x208112001010058001]))) (.tip (readPivot 11 13 1 (-1) [] [0xe02fc0800030001]))))) (.fork (.fork
  (.fork (.fork (.tip (readPivot 98 101 1 1 [] [])) (.tip (readPivot 21 23 1 1 []
  [0xe03040800058001]))) (.fork (.tip (readPivot 15 38 1 1 [] [0x303040800094001])) (.tip (readPivot
  71 73 1 1 [] [0xe03040800120001])))) (.fork (.fork (.tip (readPivot 72 75 1 1 [] [])) (.tip
  (readPivot 62 64 1 1 [] [0xe030408000fc001]))) (.tip (readPivot 94 99 1 1 []
  [0x503040800188001])))) (.fork (.fork (.fork (.tip (readPivot 63 66 1 1 [] [])) (.tip (readPivot
  46 90 1 (-1) [] [0x302fc0800164001]))) (.fork (.tip (readPivot 5 8 1 (-1) [0x20810a0c1010028001]
  [0x7e0428304240020400f050304080001c002])) (.tip (readPivot 89 92 1 (-1) []
  [0x7e04485040406200fc0890a0808090020810a0c10100fc003])))) (.fork (.fork (.tip (readPivot 54 57 1
  (-1) [] [])) (.tip (readPivot 7 52 1 1 [] [0x82041800404036010408500080802201f8112001010030003])))
  (.tip (readPivot 12 61 1 1 [] []))))))

/-- The step that scans crossing 7. -/
noncomputable def step7 : Step where
  points := [12, 15]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x31e38604])) (.tip ([0x1e38604]))) (.tip ([0x91e38604]))) (.fork (.fork (.tip ([0x31e38604]))
    (.tip ([0x51e38604]))) (.tip ([0x1e38604])))) (.fork (.fork (.fork (.tip ([0x31e38604])) (.tip
    ([0xe1e38604]))) (.tip ([0x31e38604]))) (.fork (.tip ([0xe1e38604])) (.tip ([0x1e38604])))))
    (.fork (.fork (.fork (.fork (.tip ([0x31e38604])) (.tip ([0xe1e38604]))) (.tip ([0x31e38604])))
    (.fork (.fork (.tip ([0x31e38604])) (.tip ([0xe1e38604]))) (.tip ([0x31e38604])))) (.fork (.fork
    (.fork (.tip ([0x31e38604])) (.tip ([0xe1e38604]))) (.tip ([0x31e38604]))) (.fork (.tip
    ([0x51e38604])) (.tip ([0x31e38604])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x31e38604])) (.tip ([0x31e38604]))) (.tip ([0x31e38604]))) (.fork (.fork (.tip
    ([0xe1e38604])) (.tip ([0x51e38604]))) (.tip ([0x31e38604])))) (.fork (.fork (.fork (.tip
    ([0xe1e38604])) (.tip ([0x1e38604]))) (.tip ([0x31e38604]))) (.fork (.tip ([0x51e38604])) (.tip
    ([0x31e38604]))))) (.fork (.fork (.fork (.fork (.tip ([0xe1e38604])) (.tip ([0x1e38604]))) (.tip
    ([0x31e38604]))) (.fork (.fork (.tip ([0xe1e38604])) (.tip ([0x91e38604]))) (.tip
    ([0xe1e38604])))) (.fork (.fork (.fork (.tip ([0xe1e38604])) (.tip ([0x1e38604]))) (.tip
    ([0xe1e38604]))) (.fork (.tip ([0xe1e38604])) (.tip ([0xe1e38604]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x31e3c604])) (.tip ([0x1e3c604]))) (.tip ([0x91e3c604]))) (.fork
    (.fork (.tip ([0x31e3c604])) (.tip ([0x51e3c604]))) (.tip ([0x1e3c604])))) (.fork (.fork (.fork
    (.tip ([0x31e3c604])) (.tip ([0xf1e3c604]))) (.tip ([0x31e3c604]))) (.fork (.tip ([0xf1e3c604]))
    (.tip ([0x1e3c604]))))) (.fork (.fork (.fork (.fork (.tip ([0x31e3c604])) (.tip ([0xf1e3c604])))
    (.tip ([0x31e3c604]))) (.fork (.fork (.tip ([0x31e3c604])) (.tip ([0xf1e3c604]))) (.tip
    ([0x31e3c604])))) (.fork (.fork (.fork (.tip ([0x31e3c604])) (.tip ([0xf1e3c604]))) (.tip
    ([0x31e3c604]))) (.fork (.tip ([0x51e3c604])) (.tip ([0x31e3c604])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x31e3c604])) (.tip ([0x31e3c604]))) (.tip ([0x31e3c604]))) (.fork (.fork
    (.tip ([0xf1e3c604])) (.tip ([0x51e3c604]))) (.tip ([0x31e3c604])))) (.fork (.fork (.fork (.tip
    ([0xf1e3c604])) (.tip ([0x1e3c604]))) (.tip ([0x31e3c604]))) (.fork (.tip ([0x51e3c604])) (.tip
    ([0x31e3c604]))))) (.fork (.fork (.fork (.fork (.tip ([0xf1e3c604])) (.tip ([0x1e3c604]))) (.tip
    ([0x31e3c604]))) (.fork (.fork (.tip ([0xf1e3c604])) (.tip ([0x91e3c604]))) (.tip
    ([0xf1e3c604])))) (.fork (.fork (.fork (.tip ([0xf1e3c604])) (.tip ([0x1e3c604]))) (.tip
    ([0xf1e3c604]))) (.fork (.tip ([0xf1e3c604])) (.tip ([0xf1e3c604])))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 74)) (.tip
    39)) (.fork (.fork (.tip 19) (.tip 93)) (.tip 56))) (.fork (.fork (.fork (.tip 9) (.tip 83))
    (.tip 47)) (.fork (.tip 29) (.tip 65)))) (.fork (.fork (.fork (.fork (.tip 4) (.tip 78)) (.tip
    43)) (.fork (.fork (.tip 24) (.tip 97)) (.tip 60))) (.fork (.fork (.fork (.tip 14) (.tip 88))
    (.tip 51)) (.fork (.tip 34) (.tip 69))))) (.fork (.fork (.fork (.fork (.fork (.tip 2) (.tip 76))
    (.tip 41)) (.fork (.fork (.tip 21) (.tip 95)) (.tip 58))) (.fork (.fork (.fork (.tip 11) (.tip
    86)) (.tip 49)) (.fork (.tip 32) (.tip 67)))) (.fork (.fork (.fork (.fork (.tip 6) (.tip 81))
    (.tip 45)) (.fork (.fork (.tip 26) (.tip 100)) (.tip 62))) (.fork (.fork (.fork (.tip 16) (.tip
    91)) (.tip 53)) (.fork (.tip 36) (.tip 71)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    1) (.tip 75)) (.tip 40)) (.fork (.fork (.tip 20) (.tip 94)) (.tip 57))) (.fork (.fork (.fork
    (.tip 10) (.tip 84)) (.tip 48)) (.fork (.tip 30) (.tip 66)))) (.fork (.fork (.fork (.fork (.tip
    5) (.tip 79)) (.tip 44)) (.fork (.fork (.tip 25) (.tip 98)) (.tip 61))) (.fork (.fork (.fork
    (.tip 15) (.tip 89)) (.tip 52)) (.fork (.tip 35) (.tip 70))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 3) (.tip 77)) (.tip 42)) (.fork (.fork (.tip 22) (.tip 96)) (.tip 59))) (.fork
    (.fork (.fork (.tip 12) (.tip 87)) (.tip 50)) (.fork (.tip 33) (.tip 68)))) (.fork (.fork (.fork
    (.fork (.tip 7) (.tip 82)) (.tip 46)) (.fork (.fork (.tip 27) (.tip 101)) (.tip 63))) (.fork
    (.fork (.fork (.tip 17) (.tip 92)) (.tip 54)) (.fork (.tip 37) (.tip 72))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip
    881)) (.fork (.tip 416) (.tip 1328))) (.fork (.fork (.tip 224) (.tip 1105)) (.tip 656))) (.fork
    (.fork (.fork (.tip 113) (.tip 1008)) (.tip 528)) (.fork (.fork (.tip 320) (.tip 1216)) (.tip
    768)))) (.fork (.fork (.fork (.fork (.tip 64) (.tip 944)) (.fork (.tip 480) (.tip 1376))) (.fork
    (.fork (.tip 272) (.tip 1168)) (.tip 720))) (.fork (.fork (.fork (.tip 176) (.tip 1056)) (.tip
    592)) (.fork (.fork (.tip 369) (.tip 1264)) (.tip 832))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 32) (.tip 912)) (.fork (.tip 448) (.tip 1360))) (.fork (.fork (.tip 241) (.tip 1136))
    (.tip 688))) (.fork (.fork (.fork (.tip 144) (.tip 1024)) (.tip 560)) (.fork (.fork (.tip 352)
    (.tip 1233)) (.tip 800)))) (.fork (.fork (.fork (.fork (.tip 96) (.tip 976)) (.tip 497)) (.fork
    (.fork (.tip 304) (.tip 1184)) (.tip 752))) (.fork (.fork (.fork (.tip 192) (.tip 1088)) (.tip
    624)) (.fork (.fork (.tip 400) (.tip 1296)) (.tip 864)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 16) (.tip 896)) (.fork (.tip 432) (.tip 1344))) (.fork (.fork (.tip 240) (.tip
    1120)) (.tip 672))) (.fork (.fork (.fork (.tip 128) (.tip 1009)) (.tip 544)) (.fork (.fork (.tip
    336) (.tip 1232)) (.tip 784)))) (.fork (.fork (.fork (.fork (.tip 80) (.tip 960)) (.fork (.tip
    496) (.tip 1392))) (.fork (.fork (.tip 288) (.tip 1169)) (.tip 736))) (.fork (.fork (.fork (.tip
    177) (.tip 1072)) (.tip 608)) (.fork (.fork (.tip 384) (.tip 1280)) (.tip 848))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 48) (.tip 928)) (.fork (.tip 464) (.tip 1361))) (.fork (.fork (.tip
    256) (.tip 1152)) (.tip 704))) (.fork (.fork (.fork (.tip 160) (.tip 1040)) (.tip 576)) (.fork
    (.fork (.tip 368) (.tip 1248)) (.tip 816)))) (.fork (.fork (.fork (.fork (.tip 112) (.tip 992))
    (.tip 512)) (.fork (.fork (.tip 305) (.tip 1200)) (.tip 753))) (.fork (.fork (.fork (.tip 208)
    (.tip 1104)) (.tip 640)) (.fork (.fork (.tip 401) (.tip 1312)) (.tip 880))))))) σ)
  numSlots := 102
  kept := Store.get step7Kept
  numPivots := 28
  pivot := Store.get step7Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 65))
    (.fork (.tip 36) (.tip 129))) (.fork (.fork (.tip 49) (.tip 26)) (.tip 63))) (.fork (.fork
    (.fork (.tip 35) (.tip 16)) (.tip 74)) (.fork (.fork (.tip 27) (.tip 117)) (.tip 75)))) (.fork
    (.fork (.fork (.fork (.tip 6) (.tip 93)) (.fork (.tip 42) (.tip 135))) (.fork (.fork (.tip 24)
    (.tip 79)) (.tip 71))) (.fork (.fork (.fork (.tip 46) (.tip 102)) (.tip 54)) (.fork (.fork (.tip
    8) (.tip 83)) (.tip 84))))) (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip 11)) (.fork (.tip
    39) (.tip 4))) (.fork (.fork (.tip 50) (.tip 2)) (.tip 69))) (.fork (.fork (.fork (.tip 15)
    (.tip 99)) (.tip 37)) (.fork (.fork (.tip 30) (.tip 59)) (.tip 78)))) (.fork (.fork (.fork
    (.fork (.tip 9) (.tip 68)) (.tip 29)) (.fork (.fork (.tip 13) (.tip 114)) (.tip 22))) (.fork
    (.fork (.fork (.tip 18) (.tip 25)) (.tip 58)) (.fork (.fork (.tip 55) (.tip 40)) (.tip 64))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 7) (.tip 87)) (.fork (.tip 56) (.tip 132)))
    (.fork (.fork (.tip 67) (.tip 108)) (.tip 66))) (.fork (.fork (.fork (.tip 12) (.tip 77)) (.tip
    48)) (.fork (.fork (.tip 14) (.tip 82)) (.tip 23)))) (.fork (.fork (.fork (.fork (.tip 34) (.tip
    96)) (.fork (.tip 73) (.tip 5))) (.fork (.fork (.tip 52) (.tip 38)) (.tip 61))) (.fork (.fork
    (.fork (.tip 44) (.tip 105)) (.tip 57)) (.fork (.fork (.tip 33) (.tip 123)) (.tip 47))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 19) (.tip 90)) (.fork (.tip 32) (.tip 41))) (.fork (.fork
    (.tip 21) (.tip 111)) (.tip 72))) (.fork (.fork (.fork (.tip 43) (.tip 17)) (.tip 51)) (.fork
    (.fork (.tip 31) (.tip 120)) (.tip 81)))) (.fork (.fork (.fork (.fork (.tip 70) (.tip 76)) (.tip
    45)) (.fork (.fork (.tip 53) (.tip 80)) (.tip 62))) (.fork (.fork (.fork (.tip 28) (.tip 1))
    (.tip 60)) (.fork (.fork (.tip 20) (.tip 126)) (.tip 10))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xbc78c1c40621129c28f067000e])) (.tip ([0xbc78c1c9c6211270290063c00e]))) (.tip
    ([0xbc78c1c9c60f1270290068400e]))) (.fork (.fork (.tip ([0xbc78c1c9c610127028f068400e])) (.tip
    ([0xbc78c1c70621123c290069c00e]))) (.tip ([0xbc78c1c9c621124029c063c00e])))) (.fork (.fork
    (.fork (.tip ([0xbc78c1c9c61c124028f068400e])) (.tip ([0xbc78c1c3c6211270290069c00e]))) (.tip
    ([0xbc78c1c9c61c128428f064000e]))) (.fork (.tip ([0xbc78c1c3c61c129c290068400e])) (.tip
    ([0xbc78c1c9c61c12402a1063c00e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xbc78c1c9c621124028f067000e])) (.tip ([0xbc78c1c3c61012702a1069c00e]))) (.tip
    ([0xbc78c1c9c621127028f064000e]))) (.fork (.fork (.tip ([0xbc78c1c9c610127028f068400e])) (.tip
    ([0xbc78c1c3c6211270290069c00e]))) (.tip ([0xbc78c1c9c61c124028f068400e])))) (.fork (.fork
    (.fork (.tip ([0xbc78c1c40627127028f068400e])) (.tip ([0xbc78c1c3c61c1284290069c00e]))) (.tip
    ([0xbc78c1c9c621124028f067000e]))) (.fork (.tip ([0xbc78c1c9c621123c290067000e])) (.tip
    ([0xbc78c1c9c621127028f064000e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xbc78c1c4061c129c28f068400e])) (.tip ([0xbc78c1c84610127028f069c00e]))) (.tip
    ([0xbc78c1c40621127028f069c00e]))) (.fork (.fork (.tip ([0xbc78c1c3c61012702a7068400e])) (.tip
    ([0xbc78c1c8461c123c290069c00e]))) (.tip ([0xbc78c1c8461c124028f069c00e])))) (.fork (.fork
    (.fork (.tip ([0xbc78c1c3c61c12402a7068400e])) (.tip ([0xbc78c1c9c6211270290063c00e]))) (.tip
    ([0xbc78c1c70621124028f069c00e]))) (.fork (.tip ([0xbc78c1c9c61c123c290068400e])) (.tip
    ([0xbc78c1c40621127028f069c00e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xbc78c1c3c62112402a7067000e])) (.tip ([0xbc78c1c9c61012702a1063c00e]))) (.tip
    ([0xbc78c1c4061c128428f069c00e]))) (.fork (.fork (.tip ([0xbc78c1c3c621129c290067000e])) (.tip
    ([0xbc78c1c8460f1270290069c00e]))) (.tip ([0xbc78c1c3c61c12402a1069c00e])))) (.fork (.fork
    (.fork (.tip ([0xbc78c1c3c62112702a7064000e])) (.tip ([0xbc78c1c9c61c1284290063c00e]))) (.tip
    ([0xbc78c1c3c621124029c069c00e]))) (.fork (.tip ([0xbc78c1c3c6271270290068400e])) (.tip
    ([0xbc78c1c3c6211270290069c00e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x307af1c40621129c28f067000e])) (.tip ([0x307af1c9c6211270290063c00e]))) (.tip
    ([0x307af1c9c60f1270290068400e]))) (.fork (.fork (.tip ([0x307af1c9c610127028f068400e])) (.tip
    ([0x307af1c70621123c290069c00e]))) (.tip ([0x307af1c9c621124029c063c00e])))) (.fork (.fork
    (.fork (.tip ([0x307af1c9c61c124028f068400e])) (.tip ([0x307af1c3c6211270290069c00e]))) (.tip
    ([0x307af1c9c61c128428f064000e]))) (.fork (.tip ([0x307af1c3c61c129c290068400e])) (.tip
    ([0x307af1c9c61c12402a1063c00e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x307af1c9c621124028f067000e])) (.tip ([0x307af1c3c61012702a1069c00e]))) (.tip
    ([0x307af1c9c621127028f064000e]))) (.fork (.fork (.tip ([0x307af1c9c610127028f068400e])) (.tip
    ([0x307af1c3c6211270290069c00e]))) (.tip ([0x307af1c9c61c124028f068400e])))) (.fork (.fork
    (.fork (.tip ([0x307af1c40627127028f068400e])) (.tip ([0x307af1c3c61c1284290069c00e]))) (.tip
    ([0x307af1c9c621124028f067000e]))) (.fork (.tip ([0x307af1c9c621123c290067000e])) (.tip
    ([0x307af1c9c621127028f064000e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x307af1c4061c129c28f068400e])) (.tip ([0x307af1c84610127028f069c00e]))) (.tip
    ([0x307af1c40621127028f069c00e]))) (.fork (.fork (.tip ([0x307af1c3c61012702a7068400e])) (.tip
    ([0x307af1c8461c123c290069c00e]))) (.tip ([0x307af1c8461c124028f069c00e])))) (.fork (.fork
    (.fork (.tip ([0x307af1c3c61c12402a7068400e])) (.tip ([0x307af1c9c6211270290063c00e]))) (.tip
    ([0x307af1c70621124028f069c00e]))) (.fork (.tip ([0x307af1c9c61c123c290068400e])) (.tip
    ([0x307af1c40621127028f069c00e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x307af1c3c62112402a7067000e])) (.tip ([0x307af1c9c61012702a1063c00e]))) (.tip
    ([0x307af1c4061c128428f069c00e]))) (.fork (.fork (.tip ([0x307af1c3c621129c290067000e])) (.tip
    ([0x307af1c8460f1270290069c00e]))) (.tip ([0x307af1c3c61c12402a1069c00e])))) (.fork (.fork
    (.fork (.tip ([0x307af1c3c62112702a7064000e])) (.tip ([0x307af1c9c61c1284290063c00e]))) (.tip
    ([0x307af1c3c621124029c069c00e]))) (.fork (.tip ([0x307af1c3c6271270290068400e])) (.tip
    ([0x307af1c3c6211270290069c00e])))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x40721129c2af067000a])) (.tip ([0x9c72112702af064000a]))) (.tip ([0x4072112702af069c00a])))
    (.fork (.fork (.tip ([0xbc71012702a7068400a])) (.tip ([0x9c71c128429006bc00a]))) (.tip
    ([0x9c72112402af067000a])))) (.fork (.fork (.fork (.tip ([0x9c71c12402af068400a])) (.tip
    ([0x9c71012702a106bc00a]))) (.tip ([0x9c71c12842af064000a]))) (.fork (.fork (.tip
    ([0x9c71c12bc290068400a])) (.tip ([0xbc7211270290069c00a]))) (.tip ([0x9c71c12402af068400a])))))
    (.fork (.fork (.fork (.fork (.tip ([0x9c72112402af067000a])) (.tip ([0x8471012702af069c00a])))
    (.tip ([0xbc72112702a7064000a]))) (.fork (.fork (.tip ([0xbc721129c290067000a])) (.tip
    ([0x8471c12bc290069c00a]))) (.tip ([0x8471c12402af069c00a])))) (.fork (.fork (.fork (.tip
    ([0x4072712702af068400a])) (.tip ([0x9c721127029006bc00a]))) (.tip ([0x7072112402af069c00a])))
    (.fork (.tip ([0xbc7271270290068400a])) (.tip ([0x4072112702af069c00a])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x4071c129c2af068400a])) (.tip ([0x9c721127029006bc00a]))) (.tip
    ([0x9c72112702af064000a]))) (.fork (.fork (.tip ([0x9c71012702af068400a])) (.tip
    ([0x7072112bc290069c00a]))) (.tip ([0x9c721124029c06bc00a])))) (.fork (.fork (.fork (.tip
    ([0xbc71c12402a7068400a])) (.tip ([0xbc7211270290069c00a]))) (.tip ([0xbc71c12842a7064000a])))
    (.fork (.fork (.tip ([0x9c72112bc290067000a])) (.tip ([0x8472f1270290069c00a]))) (.tip
    ([0x9c71c12402a106bc00a]))))) (.fork (.fork (.fork (.fork (.tip ([0xbc72112402a7067000a])) (.tip
    ([0xbc71012702a1069c00a]))) (.tip ([0x4071c12842af069c00a]))) (.fork (.fork (.tip
    ([0xbc71c129c290068400a])) (.tip ([0xbc71c1284290069c00a]))) (.tip ([0xbc71c12402a1069c00a]))))
    (.fork (.fork (.fork (.tip ([0x9c71012702af068400a])) (.tip ([0xbc71c1284290069c00a]))) (.tip
    ([0xbc721124029c069c00a]))) (.fork (.tip ([0x9c72f1270290068400a])) (.tip
    ([0xbc7211270290069c00a]))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xbc71012702a1069c00a])) (.tip ([0xbc72112702a7064000a]))) (.fork (.tip
    ([0xbc71012702a1069c00a])) (.tip ([0xbc7271270290068400a])))) (.fork (.fork (.tip
    ([0xbc71012702a7068400a])) (.tip ([0xbc721124029c069c00a]))) (.tip ([0xbc7211270290069c00a]))))
    (.fork (.fork (.fork (.tip ([0xbc721129c290067000a])) (.tip ([0xbc71c129c290068400a]))) (.fork
    (.tip ([0xbc721129c290067000a])) (.tip ([0xbc7211270290069c00a])))) (.fork (.fork (.tip
    ([0xbc71c129c290068400a])) (.tip ([0xbc72112702a7064000a]))) (.tip ([0xbc71c12402a7068400a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xbc7211270290069c00a])) (.tip ([0xbc71012702a7068400a])))
    (.fork (.tip ([0xbc7271270290068400a])) (.tip ([0xbc7211270290069c00a])))) (.fork (.fork (.tip
    ([0xbc7211270290069c00a])) (.tip ([0xbc71c12402a1069c00a]))) (.tip ([0xbc7211270290069c00a]))))
    (.fork (.fork (.fork (.tip ([0xbc71c12402a1069c00a])) (.tip ([0xbc71c1284290069c00a]))) (.fork
    (.tip ([0xbc72112402a7067000a])) (.tip ([0xbc71c1284290069c00a])))) (.fork (.fork (.tip
    ([0xbc721124029c069c00a])) (.tip ([0xbc72112402a7067000a]))) (.tip
    ([0xbc71c12402a7068400a])))))) i)

/-- The stage with 8 crossings scanned. -/
noncomputable def stage8 : Stage :=
  readStage 8 46 1 [12, 15, 10, 13, 6, 11, 4, 8, 1, 2, 7] [(1, 7), (2, 6), (7,
  5), (4, 8), (8, 0), (6, 10), (11, 3), (10, 12), (13, 5), (12, 14), (15, 3)] (.fork (.fork (.fork
  (.fork (.fork (.fork (.tip (readGen [] 0 128
  [0x41021400202008008204703040400a010408e0a08080040208112001010004004])) (.tip (readGen
  [0x51c38004] 4 132 [0xfc08300080804201f8112001010024002]))) (.tip (readGen [0x14002] 1
  129 [0x1f811c0c101009403f02382820200b007e04485040401300fc08e00080802201f8112001010018005])))
  (.fork (.fork (.tip (readGen [0x5060c70e1224008] 4 132
  [0x104083000808046020811c0c1010024002])) (.tip (readGen [0x90a1470e060c008] 4 132
  [0x8204700040402b00fc0890a0808042020810a0c1010074003]))) (.tip (readGen [0x38282] 3 131
  [0x7e04280040402001040890008080380208106001010064003])))) (.fork (.fork (.fork (.tip
  (readGen [0xe0a24004] 2 130
  [0x20811c00101006803f02140020200a007e04283040400c01040890a080800e020811c0c1010014005])) (.tip
  (readGen [0x51c38489060c008] 6 134 []))) (.tip (readGen [0x242851c38006] 3 131
  [0x3f020c00202014008204485040402000fc08500080803801f811c0c1010054004]))) (.fork (.fork (.tip
  (readGen [0x1470e0624006] 3 131
  [0x3f0238002020150082042800404028010408506080803801f811214101003c004])) (.tip (readGen
  [0xe0614004] 4 132 [0x10408e12080805a02081121410100ac002]))) (.tip (readGen [0xe0a24004]
  4 132 [0xfc08300080803a01f8112141010024002]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x38282] 1 129
  [0x20811c001010058041021400202008808204283040400d00fc08900080800801f811c0c101000c005])) (.tip
  (readGen [0xe1214004] 4 132 [0x7e04483040402d010408e060808046020811c001010024003])))
  (.tip (readGen [0x141831c38006] 3 131
  [0x41023818202010008204180040401f00fc0890a080802a0208112001010020004]))) (.fork (.fork (.tip
  (readGen [0x38182] 1 129
  [0x41021400202012807e04705040400d00fc089000808016020810a0c101000c004])) (.tip (readGen
  [0x91c381830a14008] 4 132 [0x1040890a080805a020811c1410100ac002]))) (.tip (readGen
  [0x2470e0a14006] 3 131
  [0x3f021418202015007e04485040402200fc08e00080803801f811c0c101006c004])))) (.fork (.fork (.fork
  (.tip (readGen [0x51224004] 2 130 [0x7e04480040401e010408e06080801c01f811c24101001c003]))
  (.tip (readGen [0x1470e060c006] 3 131
  [0x1f811c0010100b0041022428202014008204180040402000fc08506080803201f811200101003c005]))) (.tip
  (readGen [0xe0a14004] 2 130
  [0x1f810a0c10100a403f02382820200f008204709040401a010408e000808030020811c0c101005c005]))) (.fork
  (.tip (readGen [0x381851224006] 3 131
  [0x3f022400202016007e04480040401f00fc08e12080801e01f81120c1010020004])) (.tip (readGen
  [0x14002] 3 131 [0x3f023818202016007e04709040402200fc08e00080804001f811c0c101007c004]))))))
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x24002] 1 129
  [0x41021400202009808204703040400b01040890a080800c020811c141010010004])) (.tip (readGen
  [0x1470e060c006] 5 133 [0x1f81120c1010090001]))) (.tip (readGen [0x51c38004] 2 130
  [0x4c020811c00101007803f02140020200c007e044850404014010408e060808024020811200101001c006,
  0xfc0830008080]))) (.fork (.fork (.tip (readGen [0x1470e1224006] 5 133
  [0x208106001010090001])) (.tip (readGen [0x381830a14006] 3 131
  [0x10408e0a080805801f811c2410100a8002]))) (.tip (readGen [0xe0a0c004] 4 132
  [0xfc08506080804202081120c1010074002])))) (.fork (.fork (.fork (.tip (readGen
  [0x382850624006] 3 131 [0x4102381820200e008204180040401b00fc08500080802a0208112141010020004]))
  (.tip (readGen [0xe0614004] 2 130
  [0x52020811214101009c041023800202013007e04283040401700fc08300080802401f8112001010038006,
  0x10408e0a08080]))) (.tip (readGen [0x90a141831c38008] 4 132 [0x1f81060010100ac001])))
  (.fork (.fork (.tip (readGen [0x51c38184] 2 130
  [0x410238002020148082042800404026010408506080803001f8112001010030004])) (.tip (readGen
  [0x2470e0614006] 5 133 []))) (.tip (readGen [0x38289060c006] 5 133
  [0x1f8112141010090001]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0xe0a14184] 2 130
  [0x4102381820200c0082041800404017010408500080802401f8112001010014004])) (.tip (readGen
  [0x384890614006] 5 133 [0x1f811c001010090001]))) (.tip (readGen [0x90a14004] 2 130
  [0x3f023818202013808204485040401e00fc08e0a0808034020811c001010050004]))) (.fork (.fork (.tip
  (readGen [0xe0624004] 2 130
  [0x41021400202013807e04485040400e010408e0a080801801f810a0c1010014004])) (.tip (readGen
  [0x381890a14006] 5 133 []))) (.tip (readGen [0x9060c70e0a14008] 4 132
  [0x7e04283040402b00fc0890a0808046020811c001010074003])))) (.fork (.fork (.fork (.tip
  (readGen [0x1470e1224006] 3 131
  [0x41023800202011008204480040402000fc08906080801e01f811c0c1010020004])) (.tip (readGen
  [0x381890a14006] 3 131
  [0x58020811c1410100a803f023800202014007e04485040401f010408506080803601f8106001010054006,
  0xfc0890a08080]))) (.tip (readGen [0xc70e0a14006] 3 131
  [0x7e04283040401f010408906080803601f811c001010064003]))) (.fork (.tip (readGen
  [0x51c381831224008] 4 132 [0x7e04700040402d00fc08900080804201f81120c1010024003])) (.tip
  (readGen [0xe0614004] 4 132 [0x7e04485040402b00fc089060808046020811c001010084003])))))))

/-- The kept slots of step 8. -/
noncomputable def step8Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 0 1 []))
  (.tip (readKept 73 1 [0x7e04700040401100fc08e12080802001f811c0c101003c003]))) (.fork (.tip
  (readKept 32 1 [])) (.tip (readKept 96 1 [])))) (.fork (.fork (.tip (readKept 18 1
  [0x208122241010050001])) (.tip (readKept 87 1 [0x4102381820200a807e040001c020810600101002c003])))
  (.tip (readKept 42 1 [])))) (.fork (.fork (.fork (.tip (readKept 10 1 [0xfc0800010001])) (.tip
  (readKept 80 1 [0x208122241010040001]))) (.fork (.tip (readKept 36 1 [])) (.tip (readKept 100 1
  [])))) (.fork (.fork (.tip (readKept 26 1 [])) (.tip (readKept 91 1
  [0x7e040002e01f81120c101003c002]))) (.tip (readKept 47 1 []))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 4 1 [0x1040800004001])) (.tip (readKept 76 1 [0x208122001010044001]))) (.fork (.tip
  (readKept 34 1 [])) (.tip (readKept 98 1 [])))) (.fork (.fork (.tip (readKept 22 1
  [0x1f812224101000c001])) (.tip (readKept 89 1 [0x820418004040110104080001c002]))) (.tip (readKept
  45 1 [0x8204000260208112001010044002])))) (.fork (.fork (.fork (.tip (readKept 16 1 [])) (.tip
  (readKept 84 1 [0x208122241010000001]))) (.fork (.tip (readKept 39 1
  [0x3f020001600fc08900080802801f811c0c101002c003])) (.tip (readKept 102 1 [])))) (.fork (.fork
  (.tip (readKept 29 1 [0xfc080004c001])) (.tip (readKept 93 1 [0x82040000c01f81120c1010008002])))
  (.tip (readKept 60 1 [0xfc0800034001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 2 1
  [])) (.tip (readKept 74 1 [0x2081220c101003c001]))) (.fork (.tip (readKept 33 1
  [0x10408906080802401f811200101003c002])) (.tip (readKept 97 1 [])))) (.fork (.fork (.tip (readKept
  20 1 [0x1f8122241010048001])) (.tip (readKept 88 1 []))) (.tip (readKept 44 1 [])))) (.fork (.fork
  (.fork (.tip (readKept 13 1 [0xfc0800030001])) (.tip (readKept 82 1 [0x1f8122241010024001])))
  (.fork (.tip (readKept 38 1 [])) (.tip (readKept 101 1 [])))) (.fork (.fork (.tip (readKept 28 1
  [])) (.tip (readKept 92 1 []))) (.tip (readKept 48 1 [0x1040800020001]))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 7 1 [0x7e04703040400a00fc0800014002])) (.tip (readKept 78 1
  [0x1f81220c1010008001]))) (.fork (.tip (readKept 35 1 [0xfc08906080800601f8112001010008002]))
  (.tip (readKept 99 1 [])))) (.fork (.fork (.tip (readKept 24 1 [])) (.tip (readKept 90 1 [])))
  (.tip (readKept 46 1 [])))) (.fork (.fork (.fork (.tip (readKept 17 1 [0x20811c241010050001]))
  (.tip (readKept 86 1 []))) (.fork (.tip (readKept 40 1 [0x20812200101002c001])) (.tip (readKept
  103 1 [])))) (.fork (.fork (.tip (readKept 30 1 [0x1f81220c1010028001])) (.tip (readKept 94 1
  [0x1f81220c1010054001]))) (.tip (readKept 72 1 [])))))))

/-- The pivots of step 8. -/
noncomputable def step8Pivots : Store Pivot :=
  (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 70 85 1 (-1) []
  [])) (.tip (readPivot 61 81 1 (-1) [] []))) (.tip (readPivot 37 50 1 (-1) []
  [0xe02fc08000c4001]))) (.fork (.fork (.tip (readPivot 3 12 1 1 [] [0xe0304080002c001])) (.tip
  (readPivot 11 19 1 1 [] [0x10408e00080807a020811c0c1010038002]))) (.tip (readPivot 27 15 1 (-1) []
  [0x302fc0800038001])))) (.fork (.fork (.fork (.tip (readPivot 58 79 1 (-1) [] [])) (.tip
  (readPivot 14 21 1 1 [] []))) (.tip (readPivot 5 31 1 1 []
  [0x8204700040403100fc08900080801601f811c0c1010020003]))) (.fork (.fork (.tip (readPivot 69 71 1
  (-1) [] [0x1102fc0800118001])) (.tip (readPivot 54 56 1 (-1) [] [0x1102fc08000dc001]))) (.tip
  (readPivot 51 53 1 (-1) [] [0x1102fc08000d0001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot
  1 6 1 1 [] [0xe03040800014001])) (.tip (readPivot 55 77 1 (-1) [] [0x2081060010100e8001]))) (.tip
  (readPivot 64 83 1 (-1) [] [0x20811c001010118001]))) (.fork (.fork (.tip (readPivot 25 9 1 1 []
  [0x303040800020001])) (.tip (readPivot 49 95 1 (-1) [] [0x10408e12080807a020811c0c10100d0002])))
  (.tip (readPivot 43 62 1 (-1) [] [0xe02fc08000f4001])))) (.fork (.fork (.fork (.tip (readPivot 67
  23 1 (-1) [] [])) (.tip (readPivot 66 68 1 1 [] [0x110304080010c001]))) (.tip (readPivot 8 41 1 1
  [] []))) (.fork (.fork (.tip (readPivot 57 59 1 1 [] [0x11030408000e8001])) (.tip (readPivot 63 65
  1 1 [] [0x1103040800100001]))) (.tip (readPivot 52 75 1 (-1) [] [0x1f811c0010100e8001]))))))

/-- The step that scans crossing 8. -/
noncomputable def step8 : Step where
  points := [5, 16]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xe2044284])) (.tip ([0x2044284]))) (.tip ([0xe2044284]))) (.fork (.fork (.tip ([0x92044284]))
    (.tip ([0x32044284]))) (.tip ([0x112044284])))) (.fork (.fork (.fork (.tip ([0x112044284]))
    (.tip ([0x92044284]))) (.tip ([0x2044284]))) (.fork (.fork (.tip ([0x32044284])) (.tip
    ([0x32044284]))) (.tip ([0x112044284]))))) (.fork (.fork (.fork (.fork (.tip ([0x112044284]))
    (.tip ([0x92044284]))) (.tip ([0x2044284]))) (.fork (.fork (.tip ([0x32044284])) (.tip
    ([0x32044284]))) (.tip ([0x112044284])))) (.fork (.fork (.fork (.tip ([0xe2044284])) (.tip
    ([0x32044284]))) (.tip ([0x112044284]))) (.fork (.tip ([0x32044284])) (.tip ([0xe2044284]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0xe2044284])) (.tip ([0x32044284]))) (.tip
    ([0x2044284]))) (.fork (.fork (.tip ([0x92044284])) (.tip ([0x32044284]))) (.tip
    ([0x112044284])))) (.fork (.fork (.fork (.tip ([0x112044284])) (.tip ([0x32044284]))) (.tip
    ([0x2044284]))) (.fork (.fork (.tip ([0x32044284])) (.tip ([0x32044284]))) (.tip
    ([0x112044284]))))) (.fork (.fork (.fork (.fork (.tip ([0x112044284])) (.tip ([0x92044284])))
    (.tip ([0xe2044284]))) (.fork (.fork (.tip ([0x32044284])) (.tip ([0x32044284]))) (.tip
    ([0x112044284])))) (.fork (.fork (.fork (.tip ([0x92044284])) (.tip ([0x32044284]))) (.tip
    ([0x112044284]))) (.fork (.tip ([0x32044284])) (.tip ([0x32044284]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0xe2040284])) (.tip ([0x2040284]))) (.tip ([0xe2040284]))) (.fork
    (.fork (.tip ([0x92040284])) (.tip ([0x32040284]))) (.tip ([0x102040284])))) (.fork (.fork
    (.fork (.tip ([0x102040284])) (.tip ([0x92040284]))) (.tip ([0x2040284]))) (.fork (.fork (.tip
    ([0x32040284])) (.tip ([0x32040284]))) (.tip ([0x102040284]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x102040284])) (.tip ([0x92040284]))) (.tip ([0x2040284]))) (.fork (.fork (.tip
    ([0x32040284])) (.tip ([0x32040284]))) (.tip ([0x102040284])))) (.fork (.fork (.fork (.tip
    ([0xe2040284])) (.tip ([0x32040284]))) (.tip ([0x102040284]))) (.fork (.tip ([0x32040284]))
    (.tip ([0xe2040284])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0xe2040284])) (.tip
    ([0x32040284]))) (.tip ([0x2040284]))) (.fork (.fork (.tip ([0x92040284])) (.tip
    ([0x32040284]))) (.tip ([0x102040284])))) (.fork (.fork (.fork (.tip ([0x102040284])) (.tip
    ([0x32040284]))) (.tip ([0x2040284]))) (.fork (.fork (.tip ([0x32040284])) (.tip
    ([0x32040284]))) (.tip ([0x102040284]))))) (.fork (.fork (.fork (.fork (.tip ([0x102040284]))
    (.tip ([0x92040284]))) (.tip ([0xe2040284]))) (.fork (.fork (.tip ([0x32040284])) (.tip
    ([0x32040284]))) (.tip ([0x102040284])))) (.fork (.fork (.fork (.tip ([0x92040284])) (.tip
    ([0x32040284]))) (.tip ([0x102040284]))) (.fork (.tip ([0x32040284])) (.tip
    ([0x32040284])))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 76)) (.tip
    36)) (.fork (.fork (.tip 20) (.tip 92)) (.tip 54))) (.fork (.fork (.fork (.tip 10) (.tip 84))
    (.tip 44)) (.fork (.fork (.tip 28) (.tip 100)) (.tip 66)))) (.fork (.fork (.fork (.fork (.tip 4)
    (.tip 80)) (.tip 40)) (.fork (.fork (.tip 24) (.tip 96)) (.tip 60))) (.fork (.fork (.fork (.tip
    16) (.tip 88)) (.tip 48)) (.fork (.tip 32) (.tip 72))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 2) (.tip 78)) (.tip 38)) (.fork (.fork (.tip 22) (.tip 94)) (.tip 57))) (.fork (.fork
    (.fork (.tip 13) (.tip 86)) (.tip 46)) (.fork (.fork (.tip 30) (.tip 102)) (.tip 69)))) (.fork
    (.fork (.fork (.fork (.tip 7) (.tip 82)) (.tip 42)) (.fork (.fork (.tip 26) (.tip 98)) (.tip
    63))) (.fork (.fork (.fork (.tip 18) (.tip 90)) (.tip 51)) (.fork (.tip 34) (.tip 74))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1) (.tip 77)) (.tip 37)) (.fork (.fork (.tip 21)
    (.tip 93)) (.tip 55))) (.fork (.fork (.fork (.tip 11) (.tip 85)) (.tip 45)) (.fork (.fork (.tip
    29) (.tip 101)) (.tip 67)))) (.fork (.fork (.fork (.fork (.tip 5) (.tip 81)) (.tip 41)) (.fork
    (.fork (.tip 25) (.tip 97)) (.tip 61))) (.fork (.fork (.fork (.tip 17) (.tip 89)) (.tip 49))
    (.fork (.tip 33) (.tip 73))))) (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip 79)) (.tip 39))
    (.fork (.fork (.tip 23) (.tip 95)) (.tip 58))) (.fork (.fork (.fork (.tip 14) (.tip 87)) (.tip
    47)) (.fork (.fork (.tip 31) (.tip 103)) (.tip 70)))) (.fork (.fork (.fork (.fork (.tip 8) (.tip
    83)) (.tip 43)) (.fork (.fork (.tip 27) (.tip 99)) (.tip 64))) (.fork (.fork (.fork (.tip 19)
    (.tip 91)) (.tip 52)) (.fork (.tip 35) (.tip 75))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip
    880)) (.fork (.tip 448) (.tip 1344))) (.fork (.fork (.tip 192) (.tip 1088)) (.tip 704))) (.fork
    (.fork (.fork (.tip 112) (.tip 960)) (.tip 576)) (.fork (.fork (.tip 320) (.tip 1216)) (.tip
    785)))) (.fork (.fork (.fork (.fork (.tip 64) (.tip 913)) (.fork (.tip 512) (.tip 1408))) (.fork
    (.fork (.tip 256) (.tip 1152)) (.tip 752))) (.fork (.fork (.fork (.tip 145) (.tip 1024)) (.tip
    640)) (.fork (.fork (.tip 384) (.tip 1280)) (.tip 832))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 32) (.tip 896)) (.fork (.tip 480) (.tip 1376))) (.fork (.fork (.tip 224) (.tip 1120))
    (.tip 721))) (.fork (.fork (.fork (.tip 128) (.tip 992)) (.tip 608)) (.fork (.fork (.tip 352)
    (.tip 1248)) (.tip 816)))) (.fork (.fork (.fork (.fork (.tip 81) (.tip 944)) (.fork (.tip 544)
    (.tip 1440))) (.fork (.fork (.tip 288) (.tip 1184)) (.tip 768))) (.fork (.fork (.fork (.tip 176)
    (.tip 1056)) (.tip 672)) (.fork (.fork (.tip 416) (.tip 1312)) (.tip 849)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 16) (.tip 881)) (.fork (.tip 464) (.tip 1360))) (.fork (.fork
    (.tip 208) (.tip 1104)) (.tip 720))) (.fork (.fork (.fork (.tip 113) (.tip 976)) (.tip 592))
    (.fork (.fork (.tip 336) (.tip 1232)) (.tip 800)))) (.fork (.fork (.fork (.fork (.tip 80) (.tip
    928)) (.fork (.tip 528) (.tip 1424))) (.fork (.fork (.tip 272) (.tip 1168)) (.tip 753))) (.fork
    (.fork (.fork (.tip 160) (.tip 1040)) (.tip 656)) (.fork (.fork (.tip 400) (.tip 1296)) (.tip
    848))))) (.fork (.fork (.fork (.fork (.fork (.tip 48) (.tip 912)) (.fork (.tip 496) (.tip
    1392))) (.fork (.fork (.tip 240) (.tip 1136)) (.tip 736))) (.fork (.fork (.fork (.tip 144) (.tip
    1008)) (.tip 624)) (.fork (.fork (.tip 368) (.tip 1264)) (.tip 817)))) (.fork (.fork (.fork
    (.fork (.tip 96) (.tip 945)) (.fork (.tip 560) (.tip 1456))) (.fork (.fork (.tip 304) (.tip
    1200)) (.tip 784))) (.fork (.fork (.fork (.tip 177) (.tip 1072)) (.tip 688)) (.fork (.fork (.tip
    432) (.tip 1328)) (.tip 864))))))) σ)
  numSlots := 104
  kept := Store.get step8Kept
  numPivots := 24
  pivot := Store.get step8Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 28))
    (.fork (.tip 48) (.tip 144))) (.fork (.fork (.tip 18) (.tip 108)) (.tip 87))) (.fork (.fork
    (.fork (.tip 34) (.tip 93)) (.tip 69)) (.fork (.fork (.tip 33) (.tip 123)) (.tip 68)))) (.fork
    (.fork (.fork (.fork (.tip 6) (.tip 59)) (.fork (.tip 60) (.tip 156))) (.fork (.fork (.tip 27)
    (.tip 114)) (.tip 46))) (.fork (.fork (.fork (.tip 14) (.tip 102)) (.tip 75)) (.fork (.fork
    (.tip 39) (.tip 135)) (.tip 90))))) (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip 58))
    (.fork (.tip 54) (.tip 150))) (.fork (.fork (.tip 24) (.tip 111)) (.tip 26))) (.fork (.fork
    (.fork (.tip 12) (.tip 99)) (.tip 72)) (.fork (.fork (.tip 36) (.tip 129)) (.tip 7)))) (.fork
    (.fork (.fork (.fork (.tip 5) (.tip 1)) (.fork (.tip 63) (.tip 162))) (.fork (.fork (.tip 30)
    (.tip 117)) (.tip 67))) (.fork (.fork (.fork (.tip 55) (.tip 105)) (.tip 81)) (.fork (.fork
    (.tip 45) (.tip 141)) (.tip 41)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 4) (.tip
    71)) (.fork (.tip 51) (.tip 147))) (.fork (.fork (.tip 21) (.tip 50)) (.tip 64))) (.fork (.fork
    (.fork (.tip 17) (.tip 96)) (.tip 35)) (.fork (.fork (.tip 16) (.tip 126)) (.tip 22)))) (.fork
    (.fork (.fork (.fork (.tip 31) (.tip 19)) (.fork (.tip 25) (.tip 159))) (.fork (.fork (.tip 56)
    (.tip 2)) (.tip 44))) (.fork (.fork (.fork (.tip 15) (.tip 53)) (.tip 78)) (.fork (.fork (.tip
    42) (.tip 138)) (.tip 49))))) (.fork (.fork (.fork (.fork (.fork (.tip 13) (.tip 10)) (.fork
    (.tip 57) (.tip 153))) (.fork (.fork (.tip 62) (.tip 29)) (.tip 43))) (.fork (.fork (.fork (.tip
    61) (.tip 47)) (.tip 40)) (.fork (.fork (.tip 37) (.tip 132)) (.tip 23)))) (.fork (.fork (.fork
    (.fork (.tip 9) (.tip 20)) (.fork (.tip 66) (.tip 165))) (.fork (.fork (.tip 11) (.tip 120))
    (.tip 52))) (.fork (.fork (.fork (.tip 38) (.tip 8)) (.tip 84)) (.fork (.fork (.tip 32) (.tip
    65)) (.tip 70))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x148922040721129c2af067000e])) (.tip ([0x14892209c72112702af064000e]))) (.tip
    ([0x14892204072112702af069c00e]))) (.fork (.fork (.tip ([0x1489220bc71012702a7068400e])) (.tip
    ([0x14892209c71c128429006bc00e]))) (.tip ([0x14892209c72112402af067000e])))) (.fork (.fork
    (.fork (.tip ([0x14892209c71c12402af068400e])) (.tip ([0x14892209c71012702a106bc00e]))) (.tip
    ([0x14892209c71c12842af064000e]))) (.fork (.fork (.tip ([0x14892209c71c12bc290068400e])) (.tip
    ([0x1489220bc7211270290069c00e]))) (.tip ([0x14892209c71c12402af068400e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x14892209c72112402af067000e])) (.tip ([0x14892208471012702af069c00e])))
    (.tip ([0x1489220bc72112702a7064000e]))) (.fork (.fork (.tip ([0x1489220bc721129c290067000e]))
    (.tip ([0x14892208471c12bc290069c00e]))) (.tip ([0x14892208471c12402af069c00e])))) (.fork (.fork
    (.fork (.tip ([0x14892204072712702af068400e])) (.tip ([0x14892209c721127029006bc00e]))) (.tip
    ([0x14892207072112402af069c00e]))) (.fork (.tip ([0x1489220bc7271270290068400e])) (.tip
    ([0x14892204072112702af069c00e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x14892204071c129c2af068400e])) (.tip ([0x14892209c721127029006bc00e]))) (.tip
    ([0x14892209c72112702af064000e]))) (.fork (.fork (.tip ([0x14892209c71012702af068400e])) (.tip
    ([0x14892207072112bc290069c00e]))) (.tip ([0x14892209c721124029c06bc00e])))) (.fork (.fork
    (.fork (.tip ([0x1489220bc71c12402a7068400e])) (.tip ([0x1489220bc7211270290069c00e]))) (.tip
    ([0x1489220bc71c12842a7064000e]))) (.fork (.fork (.tip ([0x14892209c72112bc290067000e])) (.tip
    ([0x14892208472f1270290069c00e]))) (.tip ([0x14892209c71c12402a106bc00e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x1489220bc72112402a7067000e])) (.tip ([0x1489220bc71012702a1069c00e])))
    (.tip ([0x14892204071c12842af069c00e]))) (.fork (.fork (.tip ([0x1489220bc71c129c290068400e]))
    (.tip ([0x1489220bc71c1284290069c00e]))) (.tip ([0x1489220bc71c12402a1069c00e])))) (.fork (.fork
    (.fork (.tip ([0x14892209c71012702af068400e])) (.tip ([0x1489220bc71c1284290069c00e]))) (.tip
    ([0x1489220bc721124029c069c00e]))) (.fork (.tip ([0x14892209c72f1270290068400e])) (.tip
    ([0x1489220bc7211270290069c00e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x488852040721129c2af067000e])) (.tip ([0x48885209c72112702af064000e]))) (.tip
    ([0x48885204072112702af069c00e]))) (.fork (.fork (.tip ([0x4888520bc71012702a7068400e])) (.tip
    ([0x48885209c71c128429006bc00e]))) (.tip ([0x48885209c72112402af067000e])))) (.fork (.fork
    (.fork (.tip ([0x48885209c71c12402af068400e])) (.tip ([0x48885209c71012702a106bc00e]))) (.tip
    ([0x48885209c71c12842af064000e]))) (.fork (.fork (.tip ([0x48885209c71c12bc290068400e])) (.tip
    ([0x4888520bc7211270290069c00e]))) (.tip ([0x48885209c71c12402af068400e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x48885209c72112402af067000e])) (.tip ([0x48885208471012702af069c00e])))
    (.tip ([0x4888520bc72112702a7064000e]))) (.fork (.fork (.tip ([0x4888520bc721129c290067000e]))
    (.tip ([0x48885208471c12bc290069c00e]))) (.tip ([0x48885208471c12402af069c00e])))) (.fork (.fork
    (.fork (.tip ([0x48885204072712702af068400e])) (.tip ([0x48885209c721127029006bc00e]))) (.tip
    ([0x48885207072112402af069c00e]))) (.fork (.tip ([0x4888520bc7271270290068400e])) (.tip
    ([0x48885204072112702af069c00e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x48885204071c129c2af068400e])) (.tip ([0x48885209c721127029006bc00e]))) (.tip
    ([0x48885209c72112702af064000e]))) (.fork (.fork (.tip ([0x48885209c71012702af068400e])) (.tip
    ([0x48885207072112bc290069c00e]))) (.tip ([0x48885209c721124029c06bc00e])))) (.fork (.fork
    (.fork (.tip ([0x4888520bc71c12402a7068400e])) (.tip ([0x4888520bc7211270290069c00e]))) (.tip
    ([0x4888520bc71c12842a7064000e]))) (.fork (.fork (.tip ([0x48885209c72112bc290067000e])) (.tip
    ([0x48885208472f1270290069c00e]))) (.tip ([0x48885209c71c12402a106bc00e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x4888520bc72112402a7067000e])) (.tip ([0x4888520bc71012702a1069c00e])))
    (.tip ([0x48885204071c12842af069c00e]))) (.fork (.fork (.tip ([0x4888520bc71c129c290068400e]))
    (.tip ([0x4888520bc71c1284290069c00e]))) (.tip ([0x4888520bc71c12402a1069c00e])))) (.fork (.fork
    (.fork (.tip ([0x48885209c71012702af068400e])) (.tip ([0x4888520bc71c1284290069c00e]))) (.tip
    ([0x4888520bc721124029c069c00e]))) (.fork (.tip ([0x48885209c72f1270290068400e])) (.tip
    ([0x4888520bc7211270290069c00e])))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x9c8921c844af067000a])) (.tip ([0x4889c1c844af069c00a]))) (.fork (.tip
    ([0x708af1c9c492068400a])) (.tip ([0xbc8a11c70492069c00a])))) (.fork (.fork (.tip
    ([0x708a71c484af068400a])) (.tip ([0x488af1c8449c069c00a]))) (.tip ([0x848921c704af069c00a]))))
    (.fork (.fork (.fork (.tip ([0x488a71c704af068400a])) (.tip ([0x708a11c484af069c00a]))) (.fork
    (.tip ([0x708921c844af069c00a])) (.tip ([0x708af1c84492069c00a])))) (.fork (.fork (.tip
    ([0x9c8af1c70492068400a])) (.tip ([0x488af1c704a1069c00a]))) (.tip ([0x488af1c704a7068400a])))))
    (.fork (.fork (.fork (.fork (.tip ([0x488a71c844af067000a])) (.tip ([0x708a71c844af064800a])))
    (.fork (.tip ([0x708a71cbc492068400a])) (.tip ([0x848af1c70492069c00a])))) (.fork (.fork (.tip
    ([0x708a71c484af068400a])) (.tip ([0x488a71c8449c06bc00a]))) (.tip ([0x488a71c704af068400a]))))
    (.fork (.fork (.fork (.tip ([0x708921c9c4af068400a])) (.tip ([0x708a71c484a106bc00a]))) (.fork
    (.tip ([0x488a71c844af067000a])) (.tip ([0x708a11cbc492069c00a])))) (.fork (.fork (.tip
    ([0x488a71c704af068400a])) (.tip ([0x488a71c704a106bc00a]))) (.tip
    ([0x488a11c704af069c00a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x9c8921c704af068400a])) (.tip ([0x708af1c84492069c00a]))) (.fork (.tip
    ([0x488af1c9c49c068400a])) (.tip ([0x488a11c704af069c00a])))) (.fork (.fork (.tip
    ([0x708af1c484a7068400a])) (.tip ([0x708a71c8449206bc00a]))) (.tip ([0x848a71c704af064800a]))))
    (.fork (.fork (.fork (.tip ([0x488af1c704a7068400a])) (.tip ([0x708af1c484a1069c00a]))) (.fork
    (.tip ([0x708a71c844af064800a])) (.tip ([0x488af1c8449c069c00a])))) (.fork (.fork (.tip
    ([0xbc8a71c70492068400a])) (.tip ([0x848a71c7049206bc00a]))) (.tip ([0x4889c1c844af069c00a])))))
    (.fork (.fork (.fork (.fork (.tip ([0x488af1c844a7067000a])) (.tip ([0x708a71c8449206bc00a])))
    (.fork (.tip ([0x488a71cbc49c068400a])) (.tip ([0x488af1c704a1069c00a])))) (.fork (.fork (.tip
    ([0x9c8af1c84492067000a])) (.tip ([0x848af1c70492069c00a]))) (.tip ([0x848af1c704a7064800a]))))
    (.fork (.fork (.fork (.tip ([0x4889c1c9c4af068400a])) (.tip ([0x708af1c84492069c00a]))) (.fork
    (.tip ([0x708af1c844a7064800a])) (.tip ([0x488a11cbc49c069c00a])))) (.fork (.fork (.tip
    ([0xbc8a71c84492067000a])) (.tip ([0xbc89c1c84492069c00a]))) (.tip
    ([0x708921c844af069c00a]))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x488a71c704a106bc00a])) (.tip ([0x488a11c704af069c00a]))) (.tip ([0x4889c1c844af069c00a])))
    (.fork (.fork (.tip ([0x488a71c704af068400a])) (.tip ([0x488a71c704af068400a]))) (.tip
    ([0x488af1c704a7068400a])))) (.fork (.fork (.fork (.tip ([0x488a71c8449c06bc00a])) (.tip
    ([0x488af1c704a7068400a]))) (.tip ([0x488a71c844af067000a]))) (.fork (.fork (.tip
    ([0x488a71c704a106bc00a])) (.tip ([0x488a71c844af067000a]))) (.tip ([0x488af1c8449c069c00a])))))
    (.fork (.fork (.fork (.fork (.tip ([0x488a71c844af067000a])) (.tip ([0x488a71c844af067000a])))
    (.tip ([0x488af1c704a1069c00a]))) (.fork (.fork (.tip ([0x488af1c844a7067000a])) (.tip
    ([0x4889c1c844af069c00a]))) (.tip ([0x488a11c704af069c00a])))) (.fork (.fork (.fork (.tip
    ([0x488a71c704af068400a])) (.tip ([0x488a71c704af068400a]))) (.tip ([0x488af1c844a7067000a])))
    (.fork (.fork (.tip ([0x488a71c8449c06bc00a])) (.tip ([0x488af1c704a1069c00a]))) (.tip
    ([0x488af1c8449c069c00a])))))) i)

/-- The stage with 9 crossings scanned. -/
noncomputable def stage9 : Stage :=
  readStage 9 56 1 [5, 16, 12, 15, 10, 13, 6, 11, 4, 8, 1, 2, 7] [(1, 7), (2,
  6), (7, 5), (4, 8), (8, 0), (6, 10), (11, 3), (10, 12), (13, 5), (12, 14), (15, 3), (5, 17), (16,
  14)] (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [] 0 128
  [0x4102440020200a008204703040400b01040911c08080040208112001010004004])) (.tip (readGen
  [0xe2244004] 4 132 [0xfc08e06080806a020811c2410100c4002]))) (.fork (.tip (readGen
  [0x381911224006] 3 131
  [0x1f81120010100d003f022400202010807e04709040401200fc09106080802201f81120c1010024005])) (.tip
  (readGen [0x91c381832244008] 4 132
  [0x8204889040403601040911c080806402081220c10100c4003])))) (.fork (.fork (.tip (readGen
  [0x4470e1224006] 3 131
  [0x48020811200101008803f02444820200d007e04483040401200fc09112080801c01f811c0c1010024006,
  0x10408e0008080])) (.tip (readGen [0xc70e2244006] 3 131
  [0x2081120c10100b0041023800202015008204883040402100fc08e06080804001f8112001010044005]))) (.tip
  (readGen [0x92244004] 2 130
  [0x3f023818202015808204889040401f00fc0911c080803c020811c001010064004])))) (.fork (.fork (.fork
  (.tip (readGen [0x111c24004] 2 130
  [0x3c01f812200101006403f024418202006808204889040400800fc08e12080800e020811c0c1010014006,
  0x10408e0008080])) (.tip (readGen [0xe1244004] 4 132
  [0x3f02241820201b007e048890404031010408e06080804a020811c001010028004]))) (.fork (.tip
  (readGen [0x44002] 1 129
  [0x1f811c0c101009c03f02447020200e807e04889040401800fc08e00080802a01f8112001010018005])) (.tip
  (readGen [0xe0644004] 4 132 [0x82047090404036010409106080806a02081222410100c8003]))))
  (.fork (.fork (.tip (readGen [0xe0624004] 2 130
  [0x41024400202015807e04889040401001040911c080801a01f81220c1010014004])) (.tip (readGen
  [0x9060c70e2244008] 4 132
  [0x6a02081220c10100c8041023818202018807e04700040402e010409112080804a01f8106001010070006,
  0xfc0890608080]))) (.tip (readGen [0x388910624006] 5 133 [0x1f81060010100cc001])))))
  (.fork (.fork (.fork (.fork (.tip (readGen [0x44702] 1 129
  [0x20811c00101007404102440020200a808204883040400f00fc08900080800801f811c0c101000c005])) (.tip
  (readGen [0x111c38004] 4 132 [0xfc08300080804601f8112001010028002]))) (.fork (.tip
  (readGen [0x111c381831224008] 4 132
  [0x3f02380020201b007e044800404023010409106080802601f81120c1010028004])) (.tip (readGen
  [0x381892244006] 5 133 [0x1f81220c10100cc001])))) (.fork (.fork (.tip (readGen
  [0x4470e1224006] 5 133 [0x208106001010098001])) (.tip (readGen [0x111c0c004] 4 132
  [0x3f02380020201a808204483040402e00fc09106080804601f811200101004c004]))) (.tip (readGen
  [0x111c24004] 4 132 [0x7e04180040402e00fc08e06080803801f8122241010028003])))) (.fork (.fork
  (.fork (.tip (readGen [0x111224004] 2 130
  [0x3f02240020200f808204703040401000fc08e120808010020812238101001c004])) (.tip (readGen
  [0x111c38489060c008] 6 134 []))) (.fork (.tip (readGen [0x44702] 3 131
  [0x3f020c002020150082048800404022010408e0008080400208112001010038004])) (.tip (readGen
  [0x2470e0644006] 5 133 [0x1f81220c10100dc001])))) (.fork (.fork (.tip (readGen
  [0x111c24004] 4 132 [0x3f023800202018808204180040402e00fc0890608080260208122241010028004]))
  (.tip (readGen [0x44709060c006] 5 133 [0x10408e00080806601f8122241010098002]))) (.tip
  (readGen [0x2470e2244006] 3 131
  [0x1f81220c10100c0041023818202016007e04889040402400fc08e12080804001f811c001010068005])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0x24002] 1 129
  [0x4102440020200c008204703040400c010409112080800c0208122381010010004])) (.tip (readGen
  [0xe0644004] 4 132 [0x7e04889040403200fc08906080804a020811c00101008c003]))) (.fork (.tip
  (readGen [0x31c388911224008] 4 132
  [0x7e04480040403500fc08906080803801f811c24101004c003])) (.tip (readGen [0x2470e2244006] 5
  133 [0x10408906080806e020811c0c10100cc002])))) (.fork (.fork (.tip (readGen
  [0x11060c70e1224008] 4 132 [0x820418004040250104091120808038020811c0c1010028003])) (.tip
  (readGen [0x4470e060c006] 3 131
  [0x1f811c0010100d0041024448202016807e04883040402a010408300080804401f8112001010048005]))) (.tip
  (readGen [0x248911c38006] 3 131
  [0x3f020c00202016808204889040402200fc08e06080803601f8122001010068004])))) (.fork (.fork (.fork
  (.tip (readGen [0x388910624006] 3 131
  [0x1f81060010100b003f02440020200d808204483040401100fc08e06080801c0208122241010024005])) (.tip
  (readGen [0x384890644006] 5 133 [0x10409112080806601f811c001010098002]))) (.fork (.tip
  (readGen [0x111c38004] 2 130
  [0x52020811c00101007c03f02444820200c8082047030404017010409100080802c0208112001010020006,
  0xfc0830008080])) (.tip (readGen [0xc70e2244006] 5 133
  [0x10408e12080806e02081120c10100cc002])))) (.fork (.fork (.tip (readGen [0x4470e0624006] 3
  131 [0x3f023800202018008204880040402d00fc09112080802401f81220c1010038004])) (.tip
  (readGen [0x9224470e060c008] 4 132
  [0x82047000404032010409106080805c01f812224101008c003]))) (.tip (readGen [0xe2244004] 2 130
  [0x5e01f811c0c10100a003f02447020200f808204709040401e00fc08e00080802c01f811200101001c006,
  0xfc0910608080]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0xe2244184] 2 130
  [0x3f020c00202014008204880040401700fc08e06080802c01f8112001010014004])) (.tip (readGen
  [0x4470e060c006] 5 133 [0x1f81120c1010098001]))) (.fork (.tip (readGen [0x447031224006] 5
  133 [0x1f811c0010100dc001])) (.tip (readGen [0x9060c70e2244008] 6 134 [])))) (.fork
  (.fork (.tip (readGen [0x38182] 1 129
  [0x41024400202013807e0488e040400f00fc08900080801802081220c101000c004])) (.tip (readGen
  [0x381892244006] 3 131
  [0x6802081223810100c003f023800202016807e04883040402c00fc09112080804201f810600101006c006,
  0xfc0911208080]))) (.tip (readGen [0x922441831c38008] 4 132
  [0xfc0830008080640208122001010070002])))) (.fork (.fork (.fork (.tip (readGen
  [0x388911224006] 3 131 [0x3f022400202010007e04709040401a010408e06080802201f811c241010038004]))
  (.tip (readGen [0xe0644004] 2 130
  [0x5e02081222410100ac041023800202014808204883040402800fc08300080802e01f8112001010040006,
  0x1040911c08080]))) (.fork (.tip (readGen [0x441831c38006] 3 131
  [0x41023818202011008204180040402100fc0911208080360208112001010024004])) (.tip (readGen
  [0x3122470e2244008] 6 134 [])))) (.fork (.fork (.tip (readGen [0x111c38184] 2 130
  [0x41023800202017808204880040402900fc09106080802c01f8112001010034004])) (.tip (readGen
  [0x381832244006] 3 131 [0x820488e040403400fc08e12080806002081220c1010080003]))) (.tip
  (readGen [0x44002] 3 131
  [0x1f811c0c10100d003f023848202012007e04700040402200fc08e06080804201f8122381010080005])))))))

/-- The kept slots of step 9. -/
noncomputable def step9Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 0 1 []))
  (.tip (readKept 62 1 []))) (.fork (.tip (readKept 25 1 [0xfc0800010001])) (.tip (readKept 86 1
  [0x1040800020001])))) (.fork (.fork (.tip (readKept 14 1 [])) (.tip (readKept 70 1
  [0x1f812644101004c001]))) (.fork (.tip (readKept 48 1 [])) (.tip (readKept 112 1
  [0x208126441010044001]))))) (.fork (.fork (.fork (.tip (readKept 8 1 [])) (.tip (readKept 66 1
  []))) (.fork (.tip (readKept 39 1 [])) (.tip (readKept 96 1 [0xfc0800034001])))) (.fork (.fork
  (.tip (readKept 18 1 [0x208126241010070001])) (.tip (readKept 80 1 []))) (.fork (.tip (readKept 56
  1 [])) (.tip (readKept 127 1 [0x208126441010008001])))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 4 1 [])) (.tip (readKept 64 1 []))) (.fork (.tip (readKept 33 1
  [0x7e040000e01f8122381010018002])) (.tip (readKept 91 1 [0x7e040003601f8122001010054002]))))
  (.fork (.fork (.tip (readKept 16 1 [])) (.tip (readKept 75 1 []))) (.fork (.tip (readKept 52 1
  [])) (.tip (readKept 117 1 [0x208126441010004001]))))) (.fork (.fork (.fork (.tip (readKept 10 1
  [0x1f8126441010030001])) (.tip (readKept 68 1 []))) (.fork (.tip (readKept 44 1
  [0x208126441010058001])) (.tip (readKept 101 1 [0x104080005c001])))) (.fork (.fork (.tip (readKept
  21 1 [0x208112001010000001])) (.tip (readKept 82 1 [0x1f8126241010024001]))) (.tip (readKept 59 1
  [0x20812200101003c001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 2 1 [])) (.tip
  (readKept 63 1 [0x1f8122001010004001]))) (.fork (.tip (readKept 31 1 [0x208126441010068001]))
  (.tip (readKept 89 1 [0x20812644101007c001])))) (.fork (.fork (.tip (readKept 15 1
  [0xfc08e120808034020811200101004c002])) (.tip (readKept 72 1 [0x7e040003c01f8112001010070002])))
  (.fork (.tip (readKept 50 1 [0x1f8126441010054001])) (.tip (readKept 114 1 [0xfc0800038001])))))
  (.fork (.fork (.fork (.tip (readKept 9 1 [0x7e04000280208122381010030002])) (.tip (readKept 67 1
  [0x4102447020201080820400032020811c24101004c003]))) (.fork (.tip (readKept 40 1
  [0x10408e12080802c0208112001010048002])) (.tip (readKept 99 1 [0x208126441010084001])))) (.fork
  (.fork (.tip (readKept 20 1 [])) (.tip (readKept 81 1
  [0x41024448202008808204709040400900fc0800014003]))) (.tip (readKept 58 1 []))))) (.fork (.fork
  (.fork (.fork (.tip (readKept 6 1 [0x1f8126441010018001])) (.tip (readKept 65 1
  [0x4102447020200f807e04700040401500fc0800040003]))) (.fork (.tip (readKept 36 1
  [0x104080002c001])) (.tip (readKept 94 1 [0x208126441010060001])))) (.fork (.fork (.tip (readKept
  17 1 [0x41020001d00fc08e12080803801f8122241010068003])) (.tip (readKept 77 1 [0xfc0800028001])))
  (.fork (.tip (readKept 54 1 [])) (.tip (readKept 122 1 [0x208126441010048001]))))) (.fork (.fork
  (.fork (.tip (readKept 12 1 [])) (.tip (readKept 69 1
  [0x1040800080041020001e0104089000808038020812238101004c004]))) (.fork (.tip (readKept 46 1 []))
  (.tip (readKept 104 1 [0x20812644101003c001])))) (.fork (.fork (.tip (readKept 22 1
  [0x104080000c001])) (.tip (readKept 84 1 [0x208126241010000001]))) (.tip (readKept 60 1 [])))))))

/-- The pivots of step 9. -/
noncomputable def step9Pivots : Store Pivot :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 78 85 1
  (-1) [] [])) (.tip (readPivot 119 121 1 1 [] [0x13030408001e0001]))) (.tip (readPivot 106 108 1
  (-1) [] [0x1302fc08001ac001]))) (.fork (.tip (readPivot 47 88 1 (-1) [] [0xe02fc080015c001]))
  (.tip (readPivot 92 95 1 (-1) [] [0x208122241010198001])))) (.fork (.fork (.tip (readPivot 3 27 1
  1 [] [0xe03040800068001])) (.tip (readPivot 28 30 1 (-1) [] [0x1302fc0800074001]))) (.fork (.tip
  (readPivot 26 11 1 (-1) [] [0x1f8122241010094001])) (.tip (readPivot 37 19 1 (-1) [] [])))))
  (.fork (.fork (.fork (.tip (readPivot 125 128 1 (-1) [] [])) (.tip (readPivot 120 123 1 1 []
  [0x10408e1208080fa02081222410101cc002]))) (.fork (.tip (readPivot 76 79 1 (-1) []
  [0x2fc0800138001])) (.tip (readPivot 29 32 1 (-1) [] [0xfc08e0008080dc0208122001010198002]))))
  (.fork (.fork (.tip (readPivot 23 7 1 1 [] [0x1f8112001010068001])) (.tip (readPivot 42 45 1 1 []
  [0xfc08e0008080fa01f8112001010138002]))) (.fork (.tip (readPivot 61 116 1 (-1) []
  [0x2fc08001cc001])) (.tip (readPivot 53 74 1 1 [0x208112001010070001]
  [0x240bf020004900fc08e120018100a8002])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot
  115 118 1 (-1) [] [])) (.tip (readPivot 97 100 1 (-1) []
  [0x3f02444820203c00820488e040406e00fc08e0008080cc01f8122241010124004]))) (.tip (readPivot 110 113
  1 1 [] [0x1040911208080fa02081223810101cc002]))) (.fork (.tip (readPivot 73 83 1 (-1) [] []))
  (.tip (readPivot 109 111 1 1 [] [0x13030408001b8001])))) (.fork (.fork (.tip (readPivot 124 126 1
  (-1) [] [0x1302fc08001f4001])) (.tip (readPivot 34 51 1 (-1) []
  [0x10408e0008080d601f8112001010074002]))) (.fork (.tip (readPivot 55 98 1 (-1) []
  [0xe02fc0800184001])) (.tip (readPivot 41 43 1 1 [] [0x13030408000a8001]))))) (.fork (.fork (.fork
  (.tip (readPivot 1 24 1 1 [] [0xe0304080005c001])) (.tip (readPivot 107 71 1 1 [] []))) (.fork
  (.tip (readPivot 13 38 1 1 [] [0xe03040800094001])) (.tip (readPivot 49 93 1 (-1)
  [0x208122001010054001] [0x820488e000c080d6440c1020005c00fc09112001810074003])))) (.fork (.fork
  (.tip (readPivot 5 35 1 1 [0x208122381010018001] [0xe02fc080008803f024470212001020068002])) (.tip
  (readPivot 57 103 1 (-1) [] [0x2fc0800198001]))) (.fork (.tip (readPivot 102 105 1 1 []
  [0x10408e0008080e601f8122241010138002])) (.tip (readPivot 87 90 1 1 []
  [0x410244702020358082048890404061010408e0008080b801f8112001010094004])))))))

/-- The step that scans crossing 9. -/
noncomputable def step9 : Step where
  points := [3, 18]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xe244c184])) (.tip ([0x11244c184]))) (.fork (.tip ([0x13244c184])) (.tip ([0x13244c184]))))
    (.fork (.fork (.tip ([0x9244c184])) (.tip ([0x11244c184]))) (.tip ([0xe244c184])))) (.fork
    (.fork (.fork (.tip ([0x11244c184])) (.tip ([0x9244c184]))) (.fork (.tip ([0xe244c184])) (.tip
    ([0x13244c184])))) (.fork (.fork (.tip ([0x13244c184])) (.tip ([0x11244c184]))) (.tip
    ([0x11244c184]))))) (.fork (.fork (.fork (.fork (.tip ([0x11244c184])) (.tip ([0x244c184])))
    (.fork (.tip ([0x13244c184])) (.tip ([0x13244c184])))) (.fork (.fork (.tip ([0x9244c184])) (.tip
    ([0x11244c184]))) (.tip ([0x11244c184])))) (.fork (.fork (.fork (.tip ([0xe244c184])) (.tip
    ([0x9244c184]))) (.fork (.tip ([0x11244c184])) (.tip ([0x13244c184])))) (.fork (.fork (.tip
    ([0x11244c184])) (.tip ([0x11244c184]))) (.tip ([0x11244c184])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xe244c184])) (.tip ([0x13244c184]))) (.fork (.tip ([0x11244c184])) (.tip
    ([0x11244c184])))) (.fork (.fork (.tip ([0x9244c184])) (.tip ([0x13244c184]))) (.tip
    ([0x244c184])))) (.fork (.fork (.fork (.tip ([0x11244c184])) (.tip ([0x9244c184]))) (.fork (.tip
    ([0x244c184])) (.tip ([0x11244c184])))) (.fork (.fork (.tip ([0x13244c184])) (.tip
    ([0x13244c184]))) (.tip ([0x11244c184]))))) (.fork (.fork (.fork (.fork (.tip ([0x11244c184]))
    (.tip ([0x13244c184]))) (.fork (.tip ([0x11244c184])) (.tip ([0x11244c184])))) (.fork (.fork
    (.tip ([0x13244c184])) (.tip ([0x13244c184]))) (.tip ([0x244c184])))) (.fork (.fork (.fork (.tip
    ([0x11244c184])) (.tip ([0x13244c184]))) (.fork (.tip ([0x244c184])) (.tip ([0x11244c184]))))
    (.fork (.fork (.tip ([0x13244c184])) (.tip ([0x13244c184]))) (.tip ([0xe244c184]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0xe2448184])) (.tip ([0x112448184]))) (.fork (.tip
    ([0x122448184])) (.tip ([0x122448184])))) (.fork (.fork (.tip ([0x92448184])) (.tip
    ([0x112448184]))) (.tip ([0xe2448184])))) (.fork (.fork (.fork (.tip ([0x112448184])) (.tip
    ([0x92448184]))) (.fork (.tip ([0xe2448184])) (.tip ([0x122448184])))) (.fork (.fork (.tip
    ([0x122448184])) (.tip ([0x112448184]))) (.tip ([0x112448184]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x112448184])) (.tip ([0x2448184]))) (.fork (.tip ([0x122448184])) (.tip
    ([0x122448184])))) (.fork (.fork (.tip ([0x92448184])) (.tip ([0x112448184]))) (.tip
    ([0x112448184])))) (.fork (.fork (.fork (.tip ([0xe2448184])) (.tip ([0x92448184]))) (.fork
    (.tip ([0x112448184])) (.tip ([0x122448184])))) (.fork (.fork (.tip ([0x112448184])) (.tip
    ([0x112448184]))) (.tip ([0x112448184])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xe2448184])) (.tip ([0x122448184]))) (.fork (.tip ([0x112448184])) (.tip ([0x112448184]))))
    (.fork (.fork (.tip ([0x92448184])) (.tip ([0x122448184]))) (.tip ([0x2448184])))) (.fork (.fork
    (.fork (.tip ([0x112448184])) (.tip ([0x92448184]))) (.fork (.tip ([0x2448184])) (.tip
    ([0x112448184])))) (.fork (.fork (.tip ([0x122448184])) (.tip ([0x122448184]))) (.tip
    ([0x112448184]))))) (.fork (.fork (.fork (.fork (.tip ([0x112448184])) (.tip ([0x122448184])))
    (.fork (.tip ([0x112448184])) (.tip ([0x112448184])))) (.fork (.fork (.tip ([0x122448184]))
    (.tip ([0x122448184]))) (.tip ([0x2448184])))) (.fork (.fork (.fork (.tip ([0x112448184])) (.tip
    ([0x122448184]))) (.fork (.tip ([0x2448184])) (.tip ([0x112448184])))) (.fork (.fork (.tip
    ([0x122448184])) (.tip ([0x122448184]))) (.tip ([0xe2448184])))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 70)) (.fork
    (.tip 36) (.tip 109))) (.fork (.fork (.tip 16) (.tip 89)) (.tip 54))) (.fork (.fork (.fork (.tip
    8) (.tip 80)) (.fork (.tip 46) (.tip 119))) (.fork (.fork (.tip 25) (.tip 99)) (.tip 62))))
    (.fork (.fork (.fork (.fork (.tip 4) (.tip 75)) (.fork (.tip 41) (.tip 114))) (.fork (.fork
    (.tip 20) (.tip 94)) (.tip 58))) (.fork (.fork (.fork (.tip 12) (.tip 84)) (.fork (.tip 50)
    (.tip 124))) (.fork (.fork (.tip 31) (.tip 104)) (.tip 66))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 2) (.tip 72)) (.fork (.tip 39) (.tip 112))) (.fork (.fork (.tip 18) (.tip 91))
    (.tip 56))) (.fork (.fork (.fork (.tip 10) (.tip 82)) (.fork (.tip 48) (.tip 122))) (.fork
    (.fork (.tip 28) (.tip 101)) (.tip 64)))) (.fork (.fork (.fork (.fork (.tip 6) (.tip 77)) (.fork
    (.tip 44) (.tip 117))) (.fork (.fork (.tip 22) (.tip 96)) (.tip 60))) (.fork (.fork (.fork (.tip
    14) (.tip 86)) (.fork (.tip 52) (.tip 127))) (.fork (.fork (.tip 33) (.tip 106)) (.tip 68))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1) (.tip 71)) (.fork (.tip 37) (.tip 110)))
    (.fork (.fork (.tip 17) (.tip 90)) (.tip 55))) (.fork (.fork (.fork (.tip 9) (.tip 81)) (.fork
    (.tip 47) (.tip 120))) (.fork (.fork (.tip 26) (.tip 100)) (.tip 63)))) (.fork (.fork (.fork
    (.fork (.tip 5) (.tip 76)) (.fork (.tip 42) (.tip 115))) (.fork (.fork (.tip 21) (.tip 95))
    (.tip 59))) (.fork (.fork (.fork (.tip 13) (.tip 85)) (.fork (.tip 51) (.tip 125))) (.fork
    (.fork (.tip 32) (.tip 105)) (.tip 67))))) (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip
    73)) (.fork (.tip 40) (.tip 113))) (.fork (.fork (.tip 19) (.tip 92)) (.tip 57))) (.fork (.fork
    (.fork (.tip 11) (.tip 83)) (.fork (.tip 49) (.tip 123))) (.fork (.fork (.tip 29) (.tip 102))
    (.tip 65)))) (.fork (.fork (.fork (.fork (.tip 7) (.tip 78)) (.fork (.tip 45) (.tip 118)))
    (.fork (.fork (.tip 23) (.tip 97)) (.tip 61))) (.fork (.fork (.fork (.tip 15) (.tip 87)) (.fork
    (.tip 53) (.tip 128))) (.fork (.fork (.tip 34) (.tip 107)) (.tip 69))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0)
    (.tip 1776)) (.tip 928)) (.fork (.tip 464) (.tip 1376))) (.fork (.fork (.tip 256) (.tip 1152))
    (.fork (.tip 672) (.tip 1568)))) (.fork (.fork (.fork (.tip 128) (.tip 1056)) (.fork (.tip 560)
    (.tip 1472))) (.fork (.fork (.tip 369) (.tip 1265)) (.fork (.tip 800) (.tip 1680))))) (.fork
    (.fork (.fork (.fork (.tip 64) (.tip 992)) (.fork (.tip 512) (.tip 1424))) (.fork (.fork (.tip
    320) (.tip 1216)) (.fork (.tip 736) (.tip 1617)))) (.fork (.fork (.fork (.tip 192) (.tip 1104))
    (.fork (.tip 608) (.tip 1521))) (.fork (.fork (.tip 416) (.tip 1328)) (.fork (.tip 864) (.tip
    1728)))))) (.fork (.fork (.fork (.fork (.fork (.tip 32) (.tip 960)) (.fork (.tip 496) (.tip
    1393))) (.fork (.fork (.tip 288) (.tip 1184)) (.fork (.tip 704) (.tip 1600)))) (.fork (.fork
    (.fork (.tip 160) (.tip 1073)) (.fork (.tip 592) (.tip 1504))) (.fork (.fork (.tip 400) (.tip
    1296)) (.fork (.tip 832) (.tip 1696))))) (.fork (.fork (.fork (.fork (.tip 96) (.tip 1024))
    (.fork (.tip 529) (.tip 1456))) (.fork (.fork (.tip 352) (.tip 1248)) (.fork (.tip 768) (.tip
    1648)))) (.fork (.fork (.fork (.tip 224) (.tip 1136)) (.fork (.tip 640) (.tip 1552))) (.fork
    (.fork (.tip 433) (.tip 1344)) (.fork (.tip 896) (.tip 1745))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 16) (.tip 944)) (.fork (.tip 480) (.tip 1392))) (.fork (.fork (.tip 272)
    (.tip 1168)) (.fork (.tip 688) (.tip 1584)))) (.fork (.fork (.fork (.tip 144) (.tip 1072))
    (.fork (.tip 576) (.tip 1488))) (.fork (.fork (.tip 384) (.tip 1280)) (.fork (.tip 816) (.tip
    1681))))) (.fork (.fork (.fork (.fork (.tip 80) (.tip 1008)) (.fork (.tip 528) (.tip 1440)))
    (.fork (.fork (.tip 336) (.tip 1232)) (.fork (.tip 752) (.tip 1632)))) (.fork (.fork (.fork
    (.tip 208) (.tip 1120)) (.fork (.tip 624) (.tip 1536))) (.fork (.fork (.tip 432) (.tip 1329))
    (.fork (.tip 880) (.tip 1744)))))) (.fork (.fork (.fork (.fork (.fork (.tip 48) (.tip 976))
    (.fork (.tip 497) (.tip 1408))) (.fork (.fork (.tip 304) (.tip 1200)) (.fork (.tip 720) (.tip
    1616)))) (.fork (.fork (.fork (.tip 176) (.tip 1088)) (.fork (.tip 593) (.tip 1520))) (.fork
    (.fork (.tip 401) (.tip 1312)) (.fork (.tip 848) (.tip 1712))))) (.fork (.fork (.fork (.fork
    (.tip 112) (.tip 1040)) (.fork (.tip 544) (.tip 1457))) (.fork (.fork (.tip 368) (.tip 1264))
    (.fork (.tip 784) (.tip 1664)))) (.fork (.fork (.fork (.tip 240) (.tip 1137)) (.fork (.tip 656)
    (.tip 1553))) (.fork (.fork (.tip 448) (.tip 1360)) (.fork (.tip 912) (.tip 1760)))))))) σ)
  numSlots := 129
  kept := Store.get step9Kept
  numPivots := 34
  pivot := Store.get step9Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0)
    (.tip 8)) (.tip 102)) (.fork (.tip 80) (.tip 156))) (.fork (.fork (.tip 30) (.tip 132)) (.fork
    (.tip 72) (.tip 168)))) (.fork (.fork (.fork (.tip 12) (.tip 123)) (.fork (.tip 63) (.tip 165)))
    (.fork (.fork (.tip 11) (.tip 26)) (.fork (.tip 84) (.tip 55))))) (.fork (.fork (.fork (.fork
    (.tip 6) (.tip 114)) (.fork (.tip 57) (.tip 101))) (.fork (.fork (.tip 39) (.tip 141)) (.fork
    (.tip 78) (.tip 44)))) (.fork (.fork (.fork (.tip 21) (.tip 31)) (.fork (.tip 66) (.tip 50)))
    (.fork (.fork (.tip 61) (.tip 73)) (.fork (.tip 93) (.tip 16)))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 3) (.tip 108)) (.fork (.tip 64) (.tip 41))) (.fork (.fork (.tip 36) (.tip 138))
    (.fork (.tip 75) (.tip 171)))) (.fork (.fork (.fork (.tip 18) (.tip 92)) (.fork (.tip 67) (.tip
    49))) (.fork (.fork (.tip 37) (.tip 95)) (.fork (.tip 87) (.tip 177))))) (.fork (.fork (.fork
    (.fork (.tip 9) (.tip 120)) (.fork (.tip 35) (.tip 46))) (.fork (.fork (.tip 45) (.tip 144))
    (.fork (.tip 81) (.tip 5)))) (.fork (.fork (.fork (.tip 24) (.tip 1)) (.fork (.tip 69) (.tip
    52))) (.fork (.fork (.tip 62) (.tip 153)) (.fork (.tip 96) (.tip 17))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 10) (.tip 105)) (.fork (.tip 54) (.tip 100))) (.fork (.fork (.tip 33)
    (.tip 135)) (.fork (.tip 82) (.tip 53)))) (.fork (.fork (.fork (.tip 15) (.tip 28)) (.fork (.tip
    88) (.tip 47))) (.fork (.fork (.tip 48) (.tip 147)) (.fork (.tip 70) (.tip 98))))) (.fork (.fork
    (.fork (.fork (.tip 22) (.tip 117)) (.fork (.tip 85) (.tip 162))) (.fork (.fork (.tip 42) (.tip
    2)) (.fork (.tip 91) (.tip 174)))) (.fork (.fork (.fork (.tip 34) (.tip 129)) (.fork (.tip 68)
    (.tip 76))) (.fork (.fork (.tip 79) (.tip 83)) (.fork (.tip 43) (.tip 7)))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 13) (.tip 111)) (.fork (.tip 23) (.tip 159))) (.fork (.fork (.tip 86)
    (.tip 29)) (.fork (.tip 65) (.tip 4)))) (.fork (.fork (.fork (.tip 38) (.tip 126)) (.fork (.tip
    89) (.tip 58))) (.fork (.fork (.tip 14) (.tip 150)) (.fork (.tip 90) (.tip 56))))) (.fork (.fork
    (.fork (.fork (.tip 20) (.tip 59)) (.fork (.tip 60) (.tip 71))) (.fork (.fork (.tip 19) (.tip
    94)) (.fork (.tip 40) (.tip 97)))) (.fork (.fork (.fork (.tip 27) (.tip 32)) (.fork (.tip 25)
    (.tip 77))) (.fork (.fork (.tip 51) (.tip 74)) (.fork (.tip 99) (.tip 180)))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xc996249c8921c844af067000e])) (.tip ([0xc996244889c1c844af069c00e]))) (.fork (.tip
    ([0xc99624708af1c9c492068400e])) (.tip ([0xc99624bc8a11c70492069c00e])))) (.fork (.fork (.tip
    ([0xc99624708a71c484af068400e])) (.tip ([0xc99624488af1c8449c069c00e]))) (.tip
    ([0xc99624848921c704af069c00e])))) (.fork (.fork (.fork (.tip ([0xc99624488a71c704af068400e]))
    (.tip ([0xc99624708a11c484af069c00e]))) (.fork (.tip ([0xc99624708921c844af069c00e])) (.tip
    ([0xc99624708af1c84492069c00e])))) (.fork (.fork (.tip ([0xc996249c8af1c70492068400e])) (.tip
    ([0xc99624488af1c704a1069c00e]))) (.tip ([0xc99624488af1c704a7068400e]))))) (.fork (.fork (.fork
    (.fork (.tip ([0xc99624488a71c844af067000e])) (.tip ([0xc99624708a71c844af064800e]))) (.fork
    (.tip ([0xc99624708a71cbc492068400e])) (.tip ([0xc99624848af1c70492069c00e])))) (.fork (.fork
    (.tip ([0xc99624708a71c484af068400e])) (.tip ([0xc99624488a71c8449c06bc00e]))) (.tip
    ([0xc99624488a71c704af068400e])))) (.fork (.fork (.fork (.tip ([0xc99624708921c9c4af068400e]))
    (.tip ([0xc99624708a71c484a106bc00e]))) (.fork (.tip ([0xc99624488a71c844af067000e])) (.tip
    ([0xc99624708a11cbc492069c00e])))) (.fork (.fork (.tip ([0xc99624488a71c704af068400e])) (.tip
    ([0xc99624488a71c704a106bc00e]))) (.tip ([0xc99624488a11c704af069c00e])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0xc996249c8921c704af068400e])) (.tip
    ([0xc99624708af1c84492069c00e]))) (.fork (.tip ([0xc99624488af1c9c49c068400e])) (.tip
    ([0xc99624488a11c704af069c00e])))) (.fork (.fork (.tip ([0xc99624708af1c484a7068400e])) (.tip
    ([0xc99624708a71c8449206bc00e]))) (.tip ([0xc99624848a71c704af064800e])))) (.fork (.fork (.fork
    (.tip ([0xc99624488af1c704a7068400e])) (.tip ([0xc99624708af1c484a1069c00e]))) (.fork (.tip
    ([0xc99624708a71c844af064800e])) (.tip ([0xc99624488af1c8449c069c00e])))) (.fork (.fork (.tip
    ([0xc99624bc8a71c70492068400e])) (.tip ([0xc99624848a71c7049206bc00e]))) (.tip
    ([0xc996244889c1c844af069c00e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xc99624488af1c844a7067000e])) (.tip ([0xc99624708a71c8449206bc00e]))) (.fork (.tip
    ([0xc99624488a71cbc49c068400e])) (.tip ([0xc99624488af1c704a1069c00e])))) (.fork (.fork (.tip
    ([0xc996249c8af1c84492067000e])) (.tip ([0xc99624848af1c70492069c00e]))) (.tip
    ([0xc99624848af1c704a7064800e])))) (.fork (.fork (.fork (.tip ([0xc996244889c1c9c4af068400e]))
    (.tip ([0xc99624708af1c84492069c00e]))) (.fork (.tip ([0xc99624708af1c844a7064800e])) (.tip
    ([0xc99624488a11cbc49c069c00e])))) (.fork (.fork (.tip ([0xc99624bc8a71c84492067000e])) (.tip
    ([0xc99624bc89c1c84492069c00e]))) (.tip ([0xc99624708921c844af069c00e]))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x58983249c8921c844af067000e])) (.tip
    ([0x58983244889c1c844af069c00e]))) (.fork (.tip ([0x5898324708af1c9c492068400e])) (.tip
    ([0x5898324bc8a11c70492069c00e])))) (.fork (.fork (.tip ([0x5898324708a71c484af068400e])) (.tip
    ([0x5898324488af1c8449c069c00e]))) (.tip ([0x5898324848921c704af069c00e])))) (.fork (.fork
    (.fork (.tip ([0x5898324488a71c704af068400e])) (.tip ([0x5898324708a11c484af069c00e]))) (.fork
    (.tip ([0x5898324708921c844af069c00e])) (.tip ([0x5898324708af1c84492069c00e])))) (.fork (.fork
    (.tip ([0x58983249c8af1c70492068400e])) (.tip ([0x5898324488af1c704a1069c00e]))) (.tip
    ([0x5898324488af1c704a7068400e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x5898324488a71c844af067000e])) (.tip ([0x5898324708a71c844af064800e]))) (.fork (.tip
    ([0x5898324708a71cbc492068400e])) (.tip ([0x5898324848af1c70492069c00e])))) (.fork (.fork (.tip
    ([0x5898324708a71c484af068400e])) (.tip ([0x5898324488a71c8449c06bc00e]))) (.tip
    ([0x5898324488a71c704af068400e])))) (.fork (.fork (.fork (.tip ([0x5898324708921c9c4af068400e]))
    (.tip ([0x5898324708a71c484a106bc00e]))) (.fork (.tip ([0x5898324488a71c844af067000e])) (.tip
    ([0x5898324708a11cbc492069c00e])))) (.fork (.fork (.tip ([0x5898324488a71c704af068400e])) (.tip
    ([0x5898324488a71c704a106bc00e]))) (.tip ([0x5898324488a11c704af069c00e])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x58983249c8921c704af068400e])) (.tip
    ([0x5898324708af1c84492069c00e]))) (.fork (.tip ([0x5898324488af1c9c49c068400e])) (.tip
    ([0x5898324488a11c704af069c00e])))) (.fork (.fork (.tip ([0x5898324708af1c484a7068400e])) (.tip
    ([0x5898324708a71c8449206bc00e]))) (.tip ([0x5898324848a71c704af064800e])))) (.fork (.fork
    (.fork (.tip ([0x5898324488af1c704a7068400e])) (.tip ([0x5898324708af1c484a1069c00e]))) (.fork
    (.tip ([0x5898324708a71c844af064800e])) (.tip ([0x5898324488af1c8449c069c00e])))) (.fork (.fork
    (.tip ([0x5898324bc8a71c70492068400e])) (.tip ([0x5898324848a71c7049206bc00e]))) (.tip
    ([0x58983244889c1c844af069c00e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x5898324488af1c844a7067000e])) (.tip ([0x5898324708a71c8449206bc00e]))) (.fork (.tip
    ([0x5898324488a71cbc49c068400e])) (.tip ([0x5898324488af1c704a1069c00e])))) (.fork (.fork (.tip
    ([0x58983249c8af1c84492067000e])) (.tip ([0x5898324848af1c70492069c00e]))) (.tip
    ([0x5898324848af1c704a7064800e])))) (.fork (.fork (.fork (.tip ([0x58983244889c1c9c4af068400e]))
    (.tip ([0x5898324708af1c84492069c00e]))) (.fork (.tip ([0x5898324708af1c844a7064800e])) (.tip
    ([0x5898324488a11cbc49c069c00e])))) (.fork (.fork (.tip ([0x5898324bc8a71c84492067000e])) (.tip
    ([0x5898324bc89c1c84492069c00e]))) (.tip ([0x5898324708921c844af069c00e])))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xbc9a72258721127000a])) (.tip ([0x9c99622bc71c128400a]))) (.fork (.tip
    ([0x589a722bc71c128400a])) (.tip ([0x5899c22bc721129c00a])))) (.fork (.fork (.tip
    ([0xbc9962270727128400a])) (.tip ([0xbc9962270721129c00a]))) (.fork (.tip
    ([0xbc99c229c721125800a])) (.tip ([0xbc996228471c129c00a]))))) (.fork (.fork (.fork (.tip
    ([0xbc996229c71c128400a])) (.tip ([0xbc996228471c129c00a]))) (.fork (.tip
    ([0x7099622bc727128400a])) (.tip ([0x589a122bc71c129c00a])))) (.fork (.fork (.tip
    ([0x9c99c22bc716128400a])) (.tip ([0xbc99c2284716129c00a]))) (.fork (.tip
    ([0xbc9a1229c71c125800a])) (.tip ([0x70996228472f129c00a])))))) (.fork (.fork (.fork (.fork
    (.tip ([0xbc996229c721127000a])) (.tip ([0xbc9962270721129c00a]))) (.fork (.tip
    ([0x589af229c721127000a])) (.tip ([0x5899c229c72112bc00a])))) (.fork (.fork (.tip
    ([0xbc99c229c716128400a])) (.tip ([0xbc99c229c721125800a]))) (.fork (.tip
    ([0x9c99c22bc721125800a])) (.tip ([0x8499622bc71c129c00a]))))) (.fork (.fork (.fork (.tip
    ([0x9c99622bc71c128400a])) (.tip ([0xbc99c2258721129c00a]))) (.fork (.tip
    ([0x70996229c72f128400a])) (.tip ([0x589a1229c71c12bc00a])))) (.fork (.fork (.tip
    ([0x5899c229c72f128400a])) (.tip ([0x8499c22bc716129c00a]))) (.tip
    ([0x589af229c71c128400a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xbc9a7225871c128400a])) (.tip ([0x589a722bc71c128400a]))) (.fork (.tip
    ([0xbc996229c71c128400a])) (.tip ([0x7099622bc721129c00a])))) (.fork (.fork (.tip
    ([0x589af2270727128400a])) (.tip ([0x5899c22bc721129c00a]))) (.fork (.tip
    ([0xbc996229c721127000a])) (.tip ([0x589a122bc71c129c00a]))))) (.fork (.fork (.fork (.tip
    ([0x589af229c71c128400a])) (.tip ([0x589af228471c129c00a]))) (.fork (.tip
    ([0x5899c22bc727128400a])) (.tip ([0x8499622bc71c129c00a])))) (.fork (.fork (.tip
    ([0xbc99c229c716128400a])) (.tip ([0x5899c228472f129c00a]))) (.tip ([0xbc996229c71c128400a])))))
    (.fork (.fork (.fork (.fork (.tip ([0x9c99622bc721127000a])) (.tip ([0x589af2270721129c00a])))
    (.fork (.tip ([0x5899c22bc727128400a])) (.tip ([0x70996229c72112bc00a])))) (.fork (.fork (.tip
    ([0x5899c229c72f128400a])) (.tip ([0x5899c229c72112bc00a]))) (.fork (.tip
    ([0xbc9a1225871c129c00a])) (.tip ([0x7099622bc721129c00a]))))) (.fork (.fork (.fork (.tip
    ([0xbc99c2258727128400a])) (.tip ([0x5899c22bc721129c00a]))) (.fork (.tip
    ([0xbc99c2258721129c00a])) (.tip ([0x84996229c71c12bc00a])))) (.fork (.fork (.tip
    ([0x589a722bc721127000a])) (.tip ([0x8499c229c71612bc00a]))) (.tip
    ([0x9c9a122bc71c125800a]))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x5899c229c72112bc00a])) (.tip ([0x5899c22bc721129c00a]))) (.tip ([0x589af2270721129c00a])))
    (.fork (.tip ([0x5899c22bc721129c00a])) (.tip ([0x5899c229c72112bc00a])))) (.fork (.fork (.tip
    ([0x589a722bc71c128400a])) (.tip ([0x589af229c71c128400a]))) (.fork (.tip
    ([0x589a722bc71c128400a])) (.tip ([0x5899c22bc727128400a]))))) (.fork (.fork (.fork (.tip
    ([0x5899c228472f129c00a])) (.tip ([0x5899c22bc721129c00a]))) (.fork (.tip
    ([0x5899c229c72112bc00a])) (.tip ([0x589af229c71c128400a])))) (.fork (.fork (.tip
    ([0x589a722bc721127000a])) (.tip ([0x5899c229c72f128400a]))) (.fork (.tip
    ([0x589a122bc71c129c00a])) (.tip ([0x5899c22bc721129c00a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x589a122bc71c129c00a])) (.tip ([0x589a122bc71c129c00a]))) (.tip
    ([0x589af228471c129c00a]))) (.fork (.tip ([0x5899c22bc721129c00a])) (.tip
    ([0x589af228471c129c00a])))) (.fork (.fork (.tip ([0x5899c228472f129c00a])) (.tip
    ([0x589af229c721127000a]))) (.fork (.tip ([0x589a122bc71c129c00a])) (.tip
    ([0x5899c229c72f128400a]))))) (.fork (.fork (.fork (.tip ([0x589a722bc721127000a])) (.tip
    ([0x589af2270721129c00a]))) (.fork (.tip ([0x5899c22bc727128400a])) (.tip
    ([0x5899c229c72112bc00a])))) (.fork (.fork (.tip ([0x589af229c721127000a])) (.tip
    ([0x589a1229c71c12bc00a]))) (.fork (.tip ([0x589a1229c71c12bc00a])) (.tip
    ([0x5899c22bc721129c00a]))))))) i)

/-- The stage with 10 crossings scanned. -/
noncomputable def stage10 : Stage :=
  readStage 10 61 1 [3, 18, 5, 16, 12, 15, 10, 13, 6, 11, 4, 8, 1, 2, 7] [(1,
  7), (2, 6), (7, 5), (4, 8), (8, 0), (6, 10), (11, 3), (10, 12), (13, 5), (12, 14), (15, 3), (5,
  17), (16, 14), (3, 19), (18, 14)] (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [] 0 128 [0x4102440020200b80820498e040400f01040911c08080040208112001010004004])) (.tip
  (readGen [0x449931c24006] 5 133 [0xfc09300080807401f8126441010084002]))) (.fork (.tip
  (readGen [0x131c24004] 2 130
  [0x4102440020201a007e04889040401300fc09322080800c01f8122381010014004])) (.tip (readGen
  [0x131c44004] 2 130
  [0x68020811c0010100c8041024c88202018807e0488e040402300fc09300080803401f811200101004c006,
  0x1040911208080])))) (.fork (.fork (.tip (readGen [0x388911224006] 3 131
  [0x1f81120010100a003f02384820200e80820498e040401400fc08e12080802201f8126441010024005])) (.tip
  (readGen [0xe2244004] 4 132 [0xfc0931c0808076020811c2410100e0002]))) (.fork (.tip
  (readGen [0x111c38004] 2 130
  [0x64020811c00101009803f02444820200e00820498e040401a01040910008080320208112001010028006,
  0xfc0930008080])) (.tip (readGen [0x2470e2244006] 5 133
  [0x10409312080807802081263810100e8002]))))) (.fork (.fork (.fork (.tip (readGen
  [0x111c24004] 2 130
  [0x4801f8122001010070041024448202005007e04709040400801040931c080800c0208126441010014006,
  0x10408e0008080])) (.tip (readGen [0x2470e2244006] 3 131
  [0x2081263810100d403f024448202016007e04709040402800fc09322080804a01f811c001010074005]))) (.fork
  (.tip (readGen [0x131c388911224008] 4 132
  [0x3f02240020201d807e04989040402000fc08e12080802c0208126441010054004])) (.tip (readGen
  [0x4c7092244006] 3 131
  [0x6c01f81264410100d403f024448202014807e04889040402701040911c080804a01f812600101007c006,
  0xfc08e0008080])))) (.fork (.fork (.tip (readGen [0x11264c70e1224008] 4 132
  [0x41024c00202017008204889040402000fc09312080802a0208126381010034004])) (.tip (readGen
  [0xe1244004] 4 132 [0x3f02444820201c00820498e040402e010409312080805a020811c001010034004])))
  (.fork (.tip (readGen [0x248911c38006] 3 131
  [0x3f024c0020201b008204889040402a00fc0931c080803e01f8122001010074004])) (.tip (readGen
  [0x13122470e2244008] 6 134 [])))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x44702]
  1 129 [0x20811c00101008804102440020200c008204991040401200fc08900080800801f812638101000c005]))
  (.tip (readGen [0xe2244004] 2 130
  [0x6201f8122381010098041023848202012008204991040402300fc08e00080803201f8112001010020006,
  0xfc0931c08080]))) (.fork (.tip (readGen [0x132244704] 2 130
  [0x41024400202019007e04700040402300fc0932208080320208112001010014004])) (.tip (readGen
  [0x4470e264c006] 3 131
  [0x2081222410100d803f024c88202019808204980040402a00fc08e00080804e01f811200101002c005])))) (.fork
  (.fork (.tip (readGen [0x4470e1224006] 3 131
  [0x5802081120010100a803f02444820200e807e04889040401100fc0931c080801801f812624101002c006,
  0x10408e0008080])) (.tip (readGen [0x111c38004] 4 132
  [0xfc09300080805601f8112001010034002]))) (.fork (.tip (readGen [0x449931c38006] 3 131
  [0x41024c70202015008204980040402900fc09112080803e0208112001010030004])) (.tip (readGen
  [0x9264c70e2244008] 6 134 []))))) (.fork (.fork (.fork (.tip (readGen [0x449931c24006] 3
  131 [0x1f81260010100d403f02440020200f808204989040401400fc0931c08080220208122241010030005]))
  (.tip (readGen [0x44002] 3 131
  [0x1f811c2410100b003f023800202015007e0498e040402900fc0911c080805001f812638101009c005]))) (.fork
  (.tip (readGen [0x447131224006] 5 133 [0xfc08e00080807801f8126441010038002])) (.tip
  (readGen [0x9224470e264c008] 4 132
  [0x4102380020201c808204991040403700fc09112080805601f8122001010078004])))) (.fork (.fork (.tip
  (readGen [0x111c389931224008] 6 134 [])) (.tip (readGen [0x4c70e1244006] 5 133
  [0x10409112080807401f811c0010100bc002]))) (.tip (readGen [0x4c8911c24006] 5 133
  [0xfc0911c080804201f8122241010038002])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x24002] 1 129
  [0x4102440020200d80820498e0404010010409112080800e0208122381010010004])) (.tip (readGen
  [0x131c24004] 6 134 []))) (.fork (.tip (readGen [0x111c24004] 4 132
  [0x3f02380020201c008204980040403700fc09312080802c0208122241010034004])) (.tip (readGen
  [0x4c70e2244006] 3 131
  [0x2081262410100d4041023800202019808204991040402900fc0931c080805001f8112001010050005])))) (.fork
  (.fork (.tip (readGen [0xe264c8911224008] 4 132 [0xfc08e12080803c0208122381010054002]))
  (.tip (readGen [0x131c44004] 4 132
  [0x3f02444820201c807e04989040402e010408e0008080560208112001010054004]))) (.fork (.tip
  (readGen [0x44702] 3 131
  [0x3f024c00202019808204880040402a010408e0008080500208112001010044004])) (.tip (readGen
  [0x4c7092244006] 5 133 [0xfc09322080807401f8122001010084002]))))) (.fork (.fork (.fork (.tip
  (readGen [0x4c8911c24006] 3 131
  [0x1f81220010100d80410238002020128082049910404011010409112080801601f811c241010024005])) (.tip
  (readGen [0x91c389932244008] 4 132
  [0x4102447020201c808204991040403800fc09112080805a01f811c001010078004]))) (.fork (.tip
  (readGen [0x4c7111224006] 5 133 [0xfc09112080804201f811c241010038002])) (.tip
  (readGen [0x9264c70e2244008] 4 132
  [0x7602081264410100e4041024c7020201c007e047000404037010409112080805c01f8126001010080006,
  0xfc0931208080])))) (.fork (.fork (.tip (readGen [0x4470e1224006] 5 133
  [0x10409300080805e01f8126241010038002])) (.tip (readGen [0x389931244006] 5 133
  [0x104093220808078020811c001010038002]))) (.tip (readGen [0x111c24004] 4 132
  [0x3f024c0020201b807e0498e0404020010409322080803c01f8122241010034004]))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0x11264c704] 2 130
  [0x3f024c00202018808204880040401a00fc0931c080803201f8112001010018004])) (.tip (readGen
  [0x389932244006] 3 131 [0x3f024c88202014007e0488e0404027010408e12080804a01f8112001010024004])))
  (.fork (.tip (readGen [0x4c7111224006] 3 131
  [0x5201f811200101009c03f024c8820200a007e04989040400c00fc08e1208080160208122381010024006,
  0xfc0890008080])) (.tip (readGen [0x111c4c004] 4 132
  [0x3f02380020201d808204989040403700fc09322080805601f8112001010058004])))) (.fork (.fork (.tip
  (readGen [0x111c389931224008] 4 132
  [0x5a01f81120010100ac03f02444820200f0082049910404016010408e12080802a01f8126241010034006,
  0x10408e0008080])) (.tip (readGen [0x4470e264c006] 5 133
  [0xfc09312080805e0208112001010038002]))) (.fork (.tip (readGen [0x92244004] 2 130
  [0x3f024c7020201a008204889040402600fc0911c0808048020811c001010070004])) (.tip (readGen
  [0x4c70e2244006] 5 133 [0x10408e12080807802081262410100e8002]))))) (.fork (.fork (.fork (.tip
  (readGen [0x111224004] 2 130
  [0x3f02240020201300820498e040401300fc08e1208080140208122381010020004])) (.tip (readGen
  [0x131c44004] 4 132 [0x41024c8820201d808204889040403900fc08e12080805a01f8112001010054004])))
  (.fork (.tip (readGen [0x44002] 1 129
  [0x1f81263810100c003f024470202011007e04889040401b00fc08e00080803001f811200101001c005])) (.tip
  (readGen [0x44709264c006] 5 133 [0x10408e00080807401f81222410100bc002])))) (.fork (.fork
  (.tip (readGen [0x4c702] 1 129
  [0x41024400202018007e0488e040401200fc089000808020020812644101000c004])) (.tip (readGen
  [0x111c38489264c008] 6 134 []))) (.tip (readGen [0x922449931c38008] 4 132
  [0xfc0930008080720208122001010080002])))))))

/-- The kept slots of step 10. -/
noncomputable def step10Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 0 1
  [])) (.tip (readKept 64 1 []))) (.fork (.tip (readKept 32 1 [])) (.tip (readKept 96 1 []))))
  (.fork (.fork (.tip (readKept 16 1 [])) (.tip (readKept 80 1 []))) (.fork (.tip (readKept 48 1
  [])) (.tip (readKept 112 1 []))))) (.fork (.fork (.fork (.tip (readKept 8 1 [])) (.tip (readKept
  72 1 []))) (.fork (.tip (readKept 40 1 [])) (.tip (readKept 104 1 [])))) (.fork (.fork (.tip
  (readKept 24 1 [])) (.tip (readKept 88 1 []))) (.fork (.tip (readKept 56 1 [])) (.tip (readKept
  120 1 [])))))) (.fork (.fork (.fork (.fork (.tip (readKept 4 1 [])) (.tip (readKept 68 1 [])))
  (.fork (.tip (readKept 36 1 [])) (.tip (readKept 100 1 [])))) (.fork (.fork (.tip (readKept 20 1
  [])) (.tip (readKept 84 1 []))) (.fork (.tip (readKept 52 1 [])) (.tip (readKept 116 1 [])))))
  (.fork (.fork (.fork (.tip (readKept 12 1 [])) (.tip (readKept 76 1 []))) (.fork (.tip (readKept
  44 1 [])) (.tip (readKept 108 1 [])))) (.fork (.fork (.tip (readKept 28 1 [])) (.tip (readKept 92
  1 []))) (.tip (readKept 60 1 [])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 2 1 []))
  (.tip (readKept 66 1 []))) (.fork (.tip (readKept 34 1 [])) (.tip (readKept 98 1 [])))) (.fork
  (.fork (.tip (readKept 18 1 [])) (.tip (readKept 82 1 []))) (.fork (.tip (readKept 50 1 [])) (.tip
  (readKept 114 1 []))))) (.fork (.fork (.fork (.tip (readKept 10 1 [])) (.tip (readKept 74 1 [])))
  (.fork (.tip (readKept 42 1 [])) (.tip (readKept 106 1 [])))) (.fork (.fork (.tip (readKept 26 1
  [])) (.tip (readKept 90 1 []))) (.tip (readKept 58 1 []))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 6 1 [])) (.tip (readKept 70 1 []))) (.fork (.tip (readKept 38 1 [])) (.tip (readKept 102
  1 [])))) (.fork (.fork (.tip (readKept 22 1 [])) (.tip (readKept 86 1 []))) (.fork (.tip (readKept
  54 1 [])) (.tip (readKept 118 1 []))))) (.fork (.fork (.fork (.tip (readKept 14 1 [])) (.tip
  (readKept 78 1 []))) (.fork (.tip (readKept 46 1 [])) (.tip (readKept 110 1 [])))) (.fork (.fork
  (.tip (readKept 30 1 [])) (.tip (readKept 94 1 []))) (.tip (readKept 62 1 []))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readKept 1 1 [])) (.tip (readKept 65 1 []))) (.fork (.tip
  (readKept 33 1 [])) (.tip (readKept 97 1 [])))) (.fork (.fork (.tip (readKept 17 1 [])) (.tip
  (readKept 81 1 []))) (.fork (.tip (readKept 49 1 [])) (.tip (readKept 113 1 []))))) (.fork (.fork
  (.fork (.tip (readKept 9 1 [])) (.tip (readKept 73 1 []))) (.fork (.tip (readKept 41 1 [])) (.tip
  (readKept 105 1 [])))) (.fork (.fork (.tip (readKept 25 1 [])) (.tip (readKept 89 1 []))) (.fork
  (.tip (readKept 57 1 [])) (.tip (readKept 121 1 [])))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 5 1 [])) (.tip (readKept 69 1 []))) (.fork (.tip (readKept 37 1 [])) (.tip (readKept 101
  1 [])))) (.fork (.fork (.tip (readKept 21 1 [])) (.tip (readKept 85 1 []))) (.fork (.tip (readKept
  53 1 [])) (.tip (readKept 117 1 []))))) (.fork (.fork (.fork (.tip (readKept 13 1 [])) (.tip
  (readKept 77 1 []))) (.fork (.tip (readKept 45 1 [])) (.tip (readKept 109 1 [])))) (.fork (.fork
  (.tip (readKept 29 1 [])) (.tip (readKept 93 1 []))) (.tip (readKept 61 1 [])))))) (.fork (.fork
  (.fork (.fork (.fork (.tip (readKept 3 1 [])) (.tip (readKept 67 1 []))) (.fork (.tip (readKept 35
  1 [])) (.tip (readKept 99 1 [])))) (.fork (.fork (.tip (readKept 19 1 [])) (.tip (readKept 83 1
  []))) (.fork (.tip (readKept 51 1 [])) (.tip (readKept 115 1 []))))) (.fork (.fork (.fork (.tip
  (readKept 11 1 [])) (.tip (readKept 75 1 []))) (.fork (.tip (readKept 43 1 [])) (.tip (readKept
  107 1 [])))) (.fork (.fork (.tip (readKept 27 1 [])) (.tip (readKept 91 1 []))) (.tip (readKept 59
  1 []))))) (.fork (.fork (.fork (.fork (.tip (readKept 7 1 [])) (.tip (readKept 71 1 []))) (.fork
  (.tip (readKept 39 1 [])) (.tip (readKept 103 1 [])))) (.fork (.fork (.tip (readKept 23 1 []))
  (.tip (readKept 87 1 []))) (.fork (.tip (readKept 55 1 [])) (.tip (readKept 119 1 []))))) (.fork
  (.fork (.fork (.tip (readKept 15 1 [])) (.tip (readKept 79 1 []))) (.fork (.tip (readKept 47 1
  [])) (.tip (readKept 111 1 [])))) (.fork (.fork (.tip (readKept 31 1 [])) (.tip (readKept 95 1
  []))) (.tip (readKept 63 1 []))))))))

/-- The pivots of step 10. -/
noncomputable def step10Pivots : Store Pivot := (.tip (readPivot 0 0 1 1 [] []))

/-- The step that scans crossing 10. -/
noncomputable def step10 : Step where
  points := [19]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x54982]))
    (.tip ([0x54982]))) (.fork (.tip ([0x54982])) (.tip ([0x54982])))) (.fork (.fork (.tip
    ([0x54982])) (.tip ([0x54982]))) (.fork (.tip ([0x54982])) (.tip ([0x54982]))))) (.fork (.fork
    (.fork (.tip ([0x54982])) (.tip ([0x54982]))) (.fork (.tip ([0x54982])) (.tip ([0x54982]))))
    (.fork (.fork (.tip ([0x54982])) (.tip ([0x54982]))) (.fork (.tip ([0x54982])) (.tip
    ([0x54982])))))) (.fork (.fork (.fork (.fork (.tip ([0x54982])) (.tip ([0x54982]))) (.fork (.tip
    ([0x54982])) (.tip ([0x54982])))) (.fork (.fork (.tip ([0x54982])) (.tip ([0x54982]))) (.fork
    (.tip ([0x54982])) (.tip ([0x54982]))))) (.fork (.fork (.fork (.tip ([0x54982])) (.tip
    ([0x54982]))) (.fork (.tip ([0x54982])) (.tip ([0x54982])))) (.fork (.fork (.tip ([0x54982]))
    (.tip ([0x54982]))) (.tip ([0x54982])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x54982]))
    (.tip ([0x54982]))) (.fork (.tip ([0x54982])) (.tip ([0x54982])))) (.fork (.fork (.tip
    ([0x54982])) (.tip ([0x54982]))) (.fork (.tip ([0x54982])) (.tip ([0x54982]))))) (.fork (.fork
    (.fork (.tip ([0x54982])) (.tip ([0x54982]))) (.fork (.tip ([0x54982])) (.tip ([0x54982]))))
    (.fork (.fork (.tip ([0x54982])) (.tip ([0x54982]))) (.tip ([0x54982]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x54982])) (.tip ([0x54982]))) (.fork (.tip ([0x54982])) (.tip ([0x54982]))))
    (.fork (.fork (.tip ([0x54982])) (.tip ([0x54982]))) (.fork (.tip ([0x54982])) (.tip
    ([0x54982]))))) (.fork (.fork (.fork (.tip ([0x54982])) (.tip ([0x54982]))) (.fork (.tip
    ([0x54982])) (.tip ([0x54982])))) (.fork (.fork (.tip ([0x54982])) (.tip ([0x54982]))) (.tip
    ([0x54982]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x50982])) (.tip
    ([0x50982]))) (.fork (.tip ([0x50982])) (.tip ([0x50982])))) (.fork (.fork (.tip ([0x50982]))
    (.tip ([0x50982]))) (.fork (.tip ([0x50982])) (.tip ([0x50982]))))) (.fork (.fork (.fork (.tip
    ([0x50982])) (.tip ([0x50982]))) (.fork (.tip ([0x50982])) (.tip ([0x50982])))) (.fork (.fork
    (.tip ([0x50982])) (.tip ([0x50982]))) (.fork (.tip ([0x50982])) (.tip ([0x50982])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x50982])) (.tip ([0x50982]))) (.fork (.tip ([0x50982])) (.tip
    ([0x50982])))) (.fork (.fork (.tip ([0x50982])) (.tip ([0x50982]))) (.fork (.tip ([0x50982]))
    (.tip ([0x50982]))))) (.fork (.fork (.fork (.tip ([0x50982])) (.tip ([0x50982]))) (.fork (.tip
    ([0x50982])) (.tip ([0x50982])))) (.fork (.fork (.tip ([0x50982])) (.tip ([0x50982]))) (.tip
    ([0x50982])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x50982])) (.tip ([0x50982])))
    (.fork (.tip ([0x50982])) (.tip ([0x50982])))) (.fork (.fork (.tip ([0x50982])) (.tip
    ([0x50982]))) (.fork (.tip ([0x50982])) (.tip ([0x50982]))))) (.fork (.fork (.fork (.tip
    ([0x50982])) (.tip ([0x50982]))) (.fork (.tip ([0x50982])) (.tip ([0x50982])))) (.fork (.fork
    (.tip ([0x50982])) (.tip ([0x50982]))) (.tip ([0x50982]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x50982])) (.tip ([0x50982]))) (.fork (.tip ([0x50982])) (.tip ([0x50982])))) (.fork (.fork
    (.tip ([0x50982])) (.tip ([0x50982]))) (.fork (.tip ([0x50982])) (.tip ([0x50982]))))) (.fork
    (.fork (.fork (.tip ([0x50982])) (.tip ([0x50982]))) (.fork (.tip ([0x50982])) (.tip
    ([0x50982])))) (.fork (.fork (.tip ([0x50982])) (.tip ([0x50982]))) (.tip ([0x50982])))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 64)) (.fork
    (.tip 32) (.tip 96))) (.fork (.fork (.tip 16) (.tip 80)) (.fork (.tip 48) (.tip 112)))) (.fork
    (.fork (.fork (.tip 8) (.tip 72)) (.fork (.tip 40) (.tip 104))) (.fork (.fork (.tip 24) (.tip
    88)) (.fork (.tip 56) (.tip 120))))) (.fork (.fork (.fork (.fork (.tip 4) (.tip 68)) (.fork
    (.tip 36) (.tip 100))) (.fork (.fork (.tip 20) (.tip 84)) (.fork (.tip 52) (.tip 116)))) (.fork
    (.fork (.fork (.tip 12) (.tip 76)) (.fork (.tip 44) (.tip 108))) (.fork (.fork (.tip 28) (.tip
    92)) (.tip 60))))) (.fork (.fork (.fork (.fork (.fork (.tip 2) (.tip 66)) (.fork (.tip 34) (.tip
    98))) (.fork (.fork (.tip 18) (.tip 82)) (.fork (.tip 50) (.tip 114)))) (.fork (.fork (.fork
    (.tip 10) (.tip 74)) (.fork (.tip 42) (.tip 106))) (.fork (.fork (.tip 26) (.tip 90)) (.tip
    58)))) (.fork (.fork (.fork (.fork (.tip 6) (.tip 70)) (.fork (.tip 38) (.tip 102))) (.fork
    (.fork (.tip 22) (.tip 86)) (.fork (.tip 54) (.tip 118)))) (.fork (.fork (.fork (.tip 14) (.tip
    78)) (.fork (.tip 46) (.tip 110))) (.fork (.fork (.tip 30) (.tip 94)) (.tip 62)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 1) (.tip 65)) (.fork (.tip 33) (.tip 97))) (.fork
    (.fork (.tip 17) (.tip 81)) (.fork (.tip 49) (.tip 113)))) (.fork (.fork (.fork (.tip 9) (.tip
    73)) (.fork (.tip 41) (.tip 105))) (.fork (.fork (.tip 25) (.tip 89)) (.fork (.tip 57) (.tip
    121))))) (.fork (.fork (.fork (.fork (.tip 5) (.tip 69)) (.fork (.tip 37) (.tip 101))) (.fork
    (.fork (.tip 21) (.tip 85)) (.fork (.tip 53) (.tip 117)))) (.fork (.fork (.fork (.tip 13) (.tip
    77)) (.fork (.tip 45) (.tip 109))) (.fork (.fork (.tip 29) (.tip 93)) (.tip 61))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 3) (.tip 67)) (.fork (.tip 35) (.tip 99))) (.fork (.fork (.tip
    19) (.tip 83)) (.fork (.tip 51) (.tip 115)))) (.fork (.fork (.fork (.tip 11) (.tip 75)) (.fork
    (.tip 43) (.tip 107))) (.fork (.fork (.tip 27) (.tip 91)) (.tip 59)))) (.fork (.fork (.fork
    (.fork (.tip 7) (.tip 71)) (.fork (.tip 39) (.tip 103))) (.fork (.fork (.tip 23) (.tip 87))
    (.fork (.tip 55) (.tip 119)))) (.fork (.fork (.fork (.tip 15) (.tip 79)) (.fork (.tip 47) (.tip
    111))) (.fork (.fork (.tip 31) (.tip 95)) (.tip 63))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip
    1024)) (.fork (.tip 512) (.tip 1536))) (.fork (.fork (.tip 256) (.tip 1280)) (.fork (.tip 768)
    (.tip 1792)))) (.fork (.fork (.fork (.tip 128) (.tip 1152)) (.fork (.tip 640) (.tip 1664)))
    (.fork (.fork (.tip 384) (.tip 1408)) (.fork (.tip 896) (.tip 1920))))) (.fork (.fork (.fork
    (.fork (.tip 64) (.tip 1088)) (.fork (.tip 576) (.tip 1600))) (.fork (.fork (.tip 320) (.tip
    1344)) (.fork (.tip 832) (.tip 1856)))) (.fork (.fork (.fork (.tip 192) (.tip 1216)) (.fork
    (.tip 704) (.tip 1728))) (.fork (.fork (.tip 448) (.tip 1472)) (.tip 960))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 32) (.tip 1056)) (.fork (.tip 544) (.tip 1568))) (.fork (.fork (.tip
    288) (.tip 1312)) (.fork (.tip 800) (.tip 1824)))) (.fork (.fork (.fork (.tip 160) (.tip 1184))
    (.fork (.tip 672) (.tip 1696))) (.fork (.fork (.tip 416) (.tip 1440)) (.tip 928)))) (.fork
    (.fork (.fork (.fork (.tip 96) (.tip 1120)) (.fork (.tip 608) (.tip 1632))) (.fork (.fork (.tip
    352) (.tip 1376)) (.fork (.tip 864) (.tip 1888)))) (.fork (.fork (.fork (.tip 224) (.tip 1248))
    (.fork (.tip 736) (.tip 1760))) (.fork (.fork (.tip 480) (.tip 1504)) (.tip 992)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 1040)) (.fork (.tip 528) (.tip 1552))) (.fork
    (.fork (.tip 272) (.tip 1296)) (.fork (.tip 784) (.tip 1808)))) (.fork (.fork (.fork (.tip 144)
    (.tip 1168)) (.fork (.tip 656) (.tip 1680))) (.fork (.fork (.tip 400) (.tip 1424)) (.fork (.tip
    912) (.tip 1936))))) (.fork (.fork (.fork (.fork (.tip 80) (.tip 1104)) (.fork (.tip 592) (.tip
    1616))) (.fork (.fork (.tip 336) (.tip 1360)) (.fork (.tip 848) (.tip 1872)))) (.fork (.fork
    (.fork (.tip 208) (.tip 1232)) (.fork (.tip 720) (.tip 1744))) (.fork (.fork (.tip 464) (.tip
    1488)) (.tip 976))))) (.fork (.fork (.fork (.fork (.fork (.tip 48) (.tip 1072)) (.fork (.tip
    560) (.tip 1584))) (.fork (.fork (.tip 304) (.tip 1328)) (.fork (.tip 816) (.tip 1840)))) (.fork
    (.fork (.fork (.tip 176) (.tip 1200)) (.fork (.tip 688) (.tip 1712))) (.fork (.fork (.tip 432)
    (.tip 1456)) (.tip 944)))) (.fork (.fork (.fork (.fork (.tip 112) (.tip 1136)) (.fork (.tip 624)
    (.tip 1648))) (.fork (.fork (.tip 368) (.tip 1392)) (.fork (.tip 880) (.tip 1904)))) (.fork
    (.fork (.fork (.tip 240) (.tip 1264)) (.fork (.tip 752) (.tip 1776))) (.fork (.fork (.tip 496)
    (.tip 1520)) (.tip 1008))))))) σ)
  numSlots := 122
  kept := Store.get step10Kept
  numPivots := 0
  pivot := Store.get step10Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip
    192)) (.fork (.tip 96) (.tip 288))) (.fork (.fork (.tip 48) (.tip 240)) (.fork (.tip 144) (.tip
    336)))) (.fork (.fork (.fork (.tip 24) (.tip 216)) (.fork (.tip 120) (.tip 312))) (.fork (.fork
    (.tip 72) (.tip 264)) (.fork (.tip 168) (.tip 360))))) (.fork (.fork (.fork (.fork (.tip 12)
    (.tip 204)) (.fork (.tip 108) (.tip 300))) (.fork (.fork (.tip 60) (.tip 252)) (.fork (.tip 156)
    (.tip 348)))) (.fork (.fork (.fork (.tip 36) (.tip 228)) (.fork (.tip 132) (.tip 324))) (.fork
    (.fork (.tip 84) (.tip 276)) (.tip 180))))) (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip
    198)) (.fork (.tip 102) (.tip 294))) (.fork (.fork (.tip 54) (.tip 246)) (.fork (.tip 150) (.tip
    342)))) (.fork (.fork (.fork (.tip 30) (.tip 222)) (.fork (.tip 126) (.tip 318))) (.fork (.fork
    (.tip 78) (.tip 270)) (.tip 174)))) (.fork (.fork (.fork (.fork (.tip 18) (.tip 210)) (.fork
    (.tip 114) (.tip 306))) (.fork (.fork (.tip 66) (.tip 258)) (.fork (.tip 162) (.tip 354))))
    (.fork (.fork (.fork (.tip 42) (.tip 234)) (.fork (.tip 138) (.tip 330))) (.fork (.fork (.tip
    90) (.tip 282)) (.tip 186)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip 195))
    (.fork (.tip 99) (.tip 291))) (.fork (.fork (.tip 51) (.tip 243)) (.fork (.tip 147) (.tip
    339)))) (.fork (.fork (.fork (.tip 27) (.tip 219)) (.fork (.tip 123) (.tip 315))) (.fork (.fork
    (.tip 75) (.tip 267)) (.fork (.tip 171) (.tip 363))))) (.fork (.fork (.fork (.fork (.tip 15)
    (.tip 207)) (.fork (.tip 111) (.tip 303))) (.fork (.fork (.tip 63) (.tip 255)) (.fork (.tip 159)
    (.tip 351)))) (.fork (.fork (.fork (.tip 39) (.tip 231)) (.fork (.tip 135) (.tip 327))) (.fork
    (.fork (.tip 87) (.tip 279)) (.tip 183))))) (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip
    201)) (.fork (.tip 105) (.tip 297))) (.fork (.fork (.tip 57) (.tip 249)) (.fork (.tip 153) (.tip
    345)))) (.fork (.fork (.fork (.tip 33) (.tip 225)) (.fork (.tip 129) (.tip 321))) (.fork (.fork
    (.tip 81) (.tip 273)) (.tip 177)))) (.fork (.fork (.fork (.fork (.tip 21) (.tip 213)) (.fork
    (.tip 117) (.tip 309))) (.fork (.fork (.tip 69) (.tip 261)) (.fork (.tip 165) (.tip 357))))
    (.fork (.fork (.fork (.tip 45) (.tip 237)) (.fork (.tip 141) (.tip 333))) (.fork (.fork (.tip
    93) (.tip 285)) (.tip 189))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4ca9a28bc9a72258721127000e])) (.tip ([0x4ca9a289c99622bc71c128400e]))) (.fork (.tip
    ([0x4ca9a28589a722bc71c128400e])) (.tip ([0x4ca9a285899c22bc721129c00e])))) (.fork (.fork (.tip
    ([0x4ca9a28bc9962270727128400e])) (.tip ([0x4ca9a28bc9962270721129c00e]))) (.fork (.tip
    ([0x4ca9a28bc99c229c721125800e])) (.tip ([0x4ca9a28bc996228471c129c00e]))))) (.fork (.fork
    (.fork (.tip ([0x4ca9a28bc996229c71c128400e])) (.tip ([0x4ca9a28bc996228471c129c00e]))) (.fork
    (.tip ([0x4ca9a287099622bc727128400e])) (.tip ([0x4ca9a28589a122bc71c129c00e])))) (.fork (.fork
    (.tip ([0x4ca9a289c99c22bc716128400e])) (.tip ([0x4ca9a28bc99c2284716129c00e]))) (.fork (.tip
    ([0x4ca9a28bc9a1229c71c125800e])) (.tip ([0x4ca9a2870996228472f129c00e])))))) (.fork (.fork
    (.fork (.fork (.tip ([0x4ca9a28bc996229c721127000e])) (.tip ([0x4ca9a28bc9962270721129c00e])))
    (.fork (.tip ([0x4ca9a28589af229c721127000e])) (.tip ([0x4ca9a285899c229c72112bc00e])))) (.fork
    (.fork (.tip ([0x4ca9a28bc99c229c716128400e])) (.tip ([0x4ca9a28bc99c229c721125800e]))) (.fork
    (.tip ([0x4ca9a289c99c22bc721125800e])) (.tip ([0x4ca9a288499622bc71c129c00e]))))) (.fork (.fork
    (.fork (.tip ([0x4ca9a289c99622bc71c128400e])) (.tip ([0x4ca9a28bc99c2258721129c00e]))) (.fork
    (.tip ([0x4ca9a2870996229c72f128400e])) (.tip ([0x4ca9a28589a1229c71c12bc00e])))) (.fork (.fork
    (.tip ([0x4ca9a285899c229c72f128400e])) (.tip ([0x4ca9a288499c22bc716129c00e]))) (.tip
    ([0x4ca9a28589af229c71c128400e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4ca9a28bc9a7225871c128400e])) (.tip ([0x4ca9a28589a722bc71c128400e]))) (.fork (.tip
    ([0x4ca9a28bc996229c71c128400e])) (.tip ([0x4ca9a287099622bc721129c00e])))) (.fork (.fork (.tip
    ([0x4ca9a28589af2270727128400e])) (.tip ([0x4ca9a285899c22bc721129c00e]))) (.fork (.tip
    ([0x4ca9a28bc996229c721127000e])) (.tip ([0x4ca9a28589a122bc71c129c00e]))))) (.fork (.fork
    (.fork (.tip ([0x4ca9a28589af229c71c128400e])) (.tip ([0x4ca9a28589af228471c129c00e]))) (.fork
    (.tip ([0x4ca9a285899c22bc727128400e])) (.tip ([0x4ca9a288499622bc71c129c00e])))) (.fork (.fork
    (.tip ([0x4ca9a28bc99c229c716128400e])) (.tip ([0x4ca9a285899c228472f129c00e]))) (.tip
    ([0x4ca9a28bc996229c71c128400e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4ca9a289c99622bc721127000e])) (.tip ([0x4ca9a28589af2270721129c00e]))) (.fork (.tip
    ([0x4ca9a285899c22bc727128400e])) (.tip ([0x4ca9a2870996229c72112bc00e])))) (.fork (.fork (.tip
    ([0x4ca9a285899c229c72f128400e])) (.tip ([0x4ca9a285899c229c72112bc00e]))) (.fork (.tip
    ([0x4ca9a28bc9a1225871c129c00e])) (.tip ([0x4ca9a287099622bc721129c00e]))))) (.fork (.fork
    (.fork (.tip ([0x4ca9a28bc99c2258727128400e])) (.tip ([0x4ca9a285899c22bc721129c00e]))) (.fork
    (.tip ([0x4ca9a28bc99c2258721129c00e])) (.tip ([0x4ca9a2884996229c71c12bc00e])))) (.fork (.fork
    (.tip ([0x4ca9a28589a722bc721127000e])) (.tip ([0x4ca9a288499c229c71612bc00e]))) (.tip
    ([0x4ca9a289c9a122bc71c125800e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x68a9328bc9a72258721127000e])) (.tip ([0x68a93289c99622bc71c128400e]))) (.fork (.tip
    ([0x68a9328589a722bc71c128400e])) (.tip ([0x68a93285899c22bc721129c00e])))) (.fork (.fork (.tip
    ([0x68a9328bc9962270727128400e])) (.tip ([0x68a9328bc9962270721129c00e]))) (.fork (.tip
    ([0x68a9328bc99c229c721125800e])) (.tip ([0x68a9328bc996228471c129c00e]))))) (.fork (.fork
    (.fork (.tip ([0x68a9328bc996229c71c128400e])) (.tip ([0x68a9328bc996228471c129c00e]))) (.fork
    (.tip ([0x68a93287099622bc727128400e])) (.tip ([0x68a9328589a122bc71c129c00e])))) (.fork (.fork
    (.tip ([0x68a93289c99c22bc716128400e])) (.tip ([0x68a9328bc99c2284716129c00e]))) (.fork (.tip
    ([0x68a9328bc9a1229c71c125800e])) (.tip ([0x68a932870996228472f129c00e])))))) (.fork (.fork
    (.fork (.fork (.tip ([0x68a9328bc996229c721127000e])) (.tip ([0x68a9328bc9962270721129c00e])))
    (.fork (.tip ([0x68a9328589af229c721127000e])) (.tip ([0x68a93285899c229c72112bc00e])))) (.fork
    (.fork (.tip ([0x68a9328bc99c229c716128400e])) (.tip ([0x68a9328bc99c229c721125800e]))) (.fork
    (.tip ([0x68a93289c99c22bc721125800e])) (.tip ([0x68a93288499622bc71c129c00e]))))) (.fork (.fork
    (.fork (.tip ([0x68a93289c99622bc71c128400e])) (.tip ([0x68a9328bc99c2258721129c00e]))) (.fork
    (.tip ([0x68a932870996229c72f128400e])) (.tip ([0x68a9328589a1229c71c12bc00e])))) (.fork (.fork
    (.tip ([0x68a93285899c229c72f128400e])) (.tip ([0x68a93288499c22bc716129c00e]))) (.tip
    ([0x68a9328589af229c71c128400e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x68a9328bc9a7225871c128400e])) (.tip ([0x68a9328589a722bc71c128400e]))) (.fork (.tip
    ([0x68a9328bc996229c71c128400e])) (.tip ([0x68a93287099622bc721129c00e])))) (.fork (.fork (.tip
    ([0x68a9328589af2270727128400e])) (.tip ([0x68a93285899c22bc721129c00e]))) (.fork (.tip
    ([0x68a9328bc996229c721127000e])) (.tip ([0x68a9328589a122bc71c129c00e]))))) (.fork (.fork
    (.fork (.tip ([0x68a9328589af229c71c128400e])) (.tip ([0x68a9328589af228471c129c00e]))) (.fork
    (.tip ([0x68a93285899c22bc727128400e])) (.tip ([0x68a93288499622bc71c129c00e])))) (.fork (.fork
    (.tip ([0x68a9328bc99c229c716128400e])) (.tip ([0x68a93285899c228472f129c00e]))) (.tip
    ([0x68a9328bc996229c71c128400e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x68a93289c99622bc721127000e])) (.tip ([0x68a9328589af2270721129c00e]))) (.fork (.tip
    ([0x68a93285899c22bc727128400e])) (.tip ([0x68a932870996229c72112bc00e])))) (.fork (.fork (.tip
    ([0x68a93285899c229c72f128400e])) (.tip ([0x68a93285899c229c72112bc00e]))) (.fork (.tip
    ([0x68a9328bc9a1225871c129c00e])) (.tip ([0x68a93287099622bc721129c00e]))))) (.fork (.fork
    (.fork (.tip ([0x68a9328bc99c2258727128400e])) (.tip ([0x68a93285899c22bc721129c00e]))) (.fork
    (.tip ([0x68a9328bc99c2258721129c00e])) (.tip ([0x68a932884996229c71c12bc00e])))) (.fork (.fork
    (.tip ([0x68a9328589a722bc721127000e])) (.tip ([0x68a93288499c229c71612bc00e]))) (.tip
    ([0x68a93289c9a122bc71c125800e])))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2f2a68a272258721127000c])) (.tip ([0x272a68a1622bc71c128400c]))) (.fork (.tip
    ([0x162a68a2722bc71c128400c])) (.tip ([0x162a68a1c22bc721129c00c])))) (.fork (.fork (.tip
    ([0x2f2a68a162270727128400c])) (.tip ([0x2f2a68a162270721129c00c]))) (.fork (.tip
    ([0x2f2a68a1c229c721125800c])) (.tip ([0x2f2a68a16228471c129c00c]))))) (.fork (.fork (.fork
    (.tip ([0x2f2a68a16229c71c128400c])) (.tip ([0x2f2a68a16228471c129c00c]))) (.fork (.tip
    ([0x1c2a68a1622bc727128400c])) (.tip ([0x162a68a2122bc71c129c00c])))) (.fork (.fork (.tip
    ([0x272a68a1c22bc716128400c])) (.tip ([0x2f2a68a1c2284716129c00c]))) (.fork (.tip
    ([0x2f2a68a21229c71c125800c])) (.tip ([0x1c2a68a16228472f129c00c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2f2a68a16229c721127000c])) (.tip ([0x2f2a68a162270721129c00c]))) (.fork (.tip
    ([0x162a68a2f229c721127000c])) (.tip ([0x162a68a1c229c72112bc00c])))) (.fork (.fork (.tip
    ([0x2f2a68a1c229c716128400c])) (.tip ([0x2f2a68a1c229c721125800c]))) (.fork (.tip
    ([0x272a68a1c22bc721125800c])) (.tip ([0x212a68a1622bc71c129c00c]))))) (.fork (.fork (.fork
    (.tip ([0x272a68a1622bc71c128400c])) (.tip ([0x2f2a68a1c2258721129c00c]))) (.fork (.tip
    ([0x1c2a68a16229c72f128400c])) (.tip ([0x162a68a21229c71c12bc00c])))) (.fork (.fork (.tip
    ([0x162a68a1c229c72f128400c])) (.tip ([0x212a68a1c22bc716129c00c]))) (.tip
    ([0x162a68a2f229c71c128400c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2f2a68a27225871c128400c])) (.tip ([0x162a68a2722bc71c128400c]))) (.fork (.tip
    ([0x2f2a68a16229c71c128400c])) (.tip ([0x1c2a68a1622bc721129c00c])))) (.fork (.fork (.tip
    ([0x162a68a2f2270727128400c])) (.tip ([0x162a68a1c22bc721129c00c]))) (.fork (.tip
    ([0x2f2a68a16229c721127000c])) (.tip ([0x162a68a2122bc71c129c00c]))))) (.fork (.fork (.fork
    (.tip ([0x162a68a2f229c71c128400c])) (.tip ([0x162a68a2f228471c129c00c]))) (.fork (.tip
    ([0x162a68a1c22bc727128400c])) (.tip ([0x212a68a1622bc71c129c00c])))) (.fork (.fork (.tip
    ([0x2f2a68a1c229c716128400c])) (.tip ([0x162a68a1c228472f129c00c]))) (.tip
    ([0x2f2a68a16229c71c128400c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x272a68a1622bc721127000c])) (.tip ([0x162a68a2f2270721129c00c]))) (.fork (.tip
    ([0x162a68a1c22bc727128400c])) (.tip ([0x1c2a68a16229c72112bc00c])))) (.fork (.fork (.tip
    ([0x162a68a1c229c72f128400c])) (.tip ([0x162a68a1c229c72112bc00c]))) (.fork (.tip
    ([0x2f2a68a21225871c129c00c])) (.tip ([0x1c2a68a1622bc721129c00c]))))) (.fork (.fork (.fork
    (.tip ([0x2f2a68a1c2258727128400c])) (.tip ([0x162a68a1c22bc721129c00c]))) (.fork (.tip
    ([0x2f2a68a1c2258721129c00c])) (.tip ([0x212a68a16229c71c12bc00c])))) (.fork (.fork (.tip
    ([0x162a68a2722bc721127000c])) (.tip ([0x212a68a1c229c71612bc00c]))) (.tip
    ([0x272a68a2122bc71c125800c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1a2abca272258721127000c])) (.tip ([0x1a2a9ca1622bc71c128400c]))) (.fork (.tip
    ([0x1a2a58a2722bc71c128400c])) (.tip ([0x1a2a58a1c22bc721129c00c])))) (.fork (.fork (.tip
    ([0x1a2abca162270727128400c])) (.tip ([0x1a2abca162270721129c00c]))) (.fork (.tip
    ([0x1a2abca1c229c721125800c])) (.tip ([0x1a2abca16228471c129c00c]))))) (.fork (.fork (.fork
    (.tip ([0x1a2abca16229c71c128400c])) (.tip ([0x1a2abca16228471c129c00c]))) (.fork (.tip
    ([0x1a2a70a1622bc727128400c])) (.tip ([0x1a2a58a2122bc71c129c00c])))) (.fork (.fork (.tip
    ([0x1a2a9ca1c22bc716128400c])) (.tip ([0x1a2abca1c2284716129c00c]))) (.fork (.tip
    ([0x1a2abca21229c71c125800c])) (.tip ([0x1a2a70a16228472f129c00c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x1a2abca16229c721127000c])) (.tip ([0x1a2abca162270721129c00c]))) (.fork (.tip
    ([0x1a2a58a2f229c721127000c])) (.tip ([0x1a2a58a1c229c72112bc00c])))) (.fork (.fork (.tip
    ([0x1a2abca1c229c716128400c])) (.tip ([0x1a2abca1c229c721125800c]))) (.fork (.tip
    ([0x1a2a9ca1c22bc721125800c])) (.tip ([0x1a2a84a1622bc71c129c00c]))))) (.fork (.fork (.fork
    (.tip ([0x1a2a9ca1622bc71c128400c])) (.tip ([0x1a2abca1c2258721129c00c]))) (.fork (.tip
    ([0x1a2a70a16229c72f128400c])) (.tip ([0x1a2a58a21229c71c12bc00c])))) (.fork (.fork (.tip
    ([0x1a2a58a1c229c72f128400c])) (.tip ([0x1a2a84a1c22bc716129c00c]))) (.tip
    ([0x1a2a58a2f229c71c128400c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1a2abca27225871c128400c])) (.tip ([0x1a2a58a2722bc71c128400c]))) (.fork (.tip
    ([0x1a2abca16229c71c128400c])) (.tip ([0x1a2a70a1622bc721129c00c])))) (.fork (.fork (.tip
    ([0x1a2a58a2f2270727128400c])) (.tip ([0x1a2a58a1c22bc721129c00c]))) (.fork (.tip
    ([0x1a2abca16229c721127000c])) (.tip ([0x1a2a58a2122bc71c129c00c]))))) (.fork (.fork (.fork
    (.tip ([0x1a2a58a2f229c71c128400c])) (.tip ([0x1a2a58a2f228471c129c00c]))) (.fork (.tip
    ([0x1a2a58a1c22bc727128400c])) (.tip ([0x1a2a84a1622bc71c129c00c])))) (.fork (.fork (.tip
    ([0x1a2abca1c229c716128400c])) (.tip ([0x1a2a58a1c228472f129c00c]))) (.tip
    ([0x1a2abca16229c71c128400c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1a2a9ca1622bc721127000c])) (.tip ([0x1a2a58a2f2270721129c00c]))) (.fork (.tip
    ([0x1a2a58a1c22bc727128400c])) (.tip ([0x1a2a70a16229c72112bc00c])))) (.fork (.fork (.tip
    ([0x1a2a58a1c229c72f128400c])) (.tip ([0x1a2a58a1c229c72112bc00c]))) (.fork (.tip
    ([0x1a2abca21225871c129c00c])) (.tip ([0x1a2a70a1622bc721129c00c]))))) (.fork (.fork (.fork
    (.tip ([0x1a2abca1c2258727128400c])) (.tip ([0x1a2a58a1c22bc721129c00c]))) (.fork (.tip
    ([0x1a2abca1c2258721129c00c])) (.tip ([0x1a2a84a16229c71c12bc00c])))) (.fork (.fork (.tip
    ([0x1a2a58a2722bc721127000c])) (.tip ([0x1a2a84a1c229c71612bc00c]))) (.tip
    ([0x1a2a9ca2122bc71c125800c])))))))) j)
  srcPairs i := readPairs (Store.get (.tip ([])) i)

/-- The stage with 11 crossings scanned. -/
noncomputable def stage11 : Stage :=
  readStage 11 122 1 [19, 3, 18, 5, 16, 12, 15, 10, 13, 6, 11, 4, 8, 1, 2, 7]
  [(1, 7), (2, 6), (7, 5), (4, 8), (8, 0), (6, 10), (11, 3), (10, 12), (13, 5), (12, 14), (15, 3),
  (5, 17), (16, 14), (3, 19), (18, 14), (19, 21)] (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [] 0 128
  [0x2081220010100b804102547020200f00820488e04040040104089000808004020812a501010004005])) (.tip
  (readGen [0x44a951c24006] 5 133 [0x7e04a80040407400fc09522080808401f812a501010104003])))
  (.fork (.tip (readGen [0x151c24004] 2 130
  [0x2081220010101a003f024448202013008204a94040402100fc09522080801801f8122381010028005])) (.tip
  (readGen [0x151c44004] 2 130
  [0xc8020812a4410101880410254a0202030807e0488e040404600fc09500080806801f8112001010098007,
  0x82048890404068010408e0008080])))) (.fork (.fork (.tip (readGen [0x388911224006] 3 131
  [0xa001f811c2410100e8041025470202014007e04709040402200fc09522080802401f812a501010044006,
  0xfc0890008080])) (.tip (readGen [0xe2244004] 4 132
  [0x7e04a8e0404076010408e1208080e0020812a501010144003]))) (.fork (.tip (readGen [0x111c38004]
  2 130 [0x9801f81222410100e004102547020201a008204880040403201040952808080620208112001010050007,
  0x7e04a800404064010408e0008080])) (.tip (readGen [0x2470e2244006] 5 133
  [0x8204a89040407801040951c08080e801f812a5010101c4003]))))) (.fork (.fork (.fork (.tip
  (readGen [0x111c24004] 2 130
  [0x70020812224101005003f023848202008008204a8e040400c0104095220808014020812a501010024007,
  0x8204700040404800fc0910008080])) (.tip (readGen [0x2470e2244006] 3 131
  [0xd401f812224101016003f023848202028007e04a91040404a00fc09528080809201f811c0010100e8006,
  0x1040951c08080]))) (.fork (.tip (readGen [0x151c388911224008] 4 132
  [0x1f81120010101d803f025448202020007e04709040402c0104095220808054020812a5010100a4005])) (.tip
  (readGen [0x547092244006] 3 131
  [0xd401f812a5010101a403f024448202029007e04889040404e01040911c080809401f812a0010100f8007,
  0x7e04700040406c00fc0952208080])))) (.fork (.fork (.tip (readGen [0x112a5470e1224008] 4 132
  [0x20812a001010170041024448202020007e04a89040402a01040951c0808034020812a501010064005])) (.tip
  (readGen [0xe1244004] 4 132
  [0x1f81222410101c004102547020202e008204a89040405a01040952808080b2020811c001010068005]))) (.fork
  (.tip (readGen [0x248911c38006] 3 131
  [0x1f812a0010101b004102444820202a007e04a8e040403e00fc09100080807401f812a5010100e4005])) (.tip
  (readGen [0x15122470e2244008] 6 134 [0x20812a5010101e4001])))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0x44702] 1 129
  [0x8802081220010100c0041025488202012007e04480040400800fc0951c080800c01f812a501010014006,
  0x10408e0008080])) (.tip (readGen [0xe2244004] 2 130
  [0x98020811c241010120041025488202023008204a94040404500fc08e00080806401f8112001010040007,
  0x7e04a8e040406200fc0911c08080]))) (.fork (.tip (readGen [0x152244704] 2 130
  [0x20812200101019003f023800202023007e04a910404032010409528080804a0208112001010028005])) (.tip
  (readGen [0x4470e2a54006] 3 131
  [0xd801f812a44101019803f0254a0202032808204a80040405400fc08e00080809c01f8112001010058006,
  0x1040911208080])))) (.fork (.fork (.tip (readGen [0x4470e1224006] 3 131
  [0xa801f81222410100e803f024448202011007e04a8e040401800fc09512080802c01f812a501010054007,
  0x8204700040405801040890008080])) (.tip (readGen [0x111c38004] 4 132
  [0x7e04a80040405601040952808080aa01f8112001010068003]))) (.fork (.tip (readGen
  [0x44a951c38006] 3 131
  [0x20812a381010150041025400202029007e04889040403e00fc09528080806a0208112001010060005])) (.tip
  (readGen [0x92a5470e2244008] 6 134 [0x20812a5010101d4001]))))) (.fork (.fork (.fork (.tip
  (readGen [0x44a951c24006] 3 131
  [0xd401f81220010100f8041025448202014007e04a8e0404022010409112080803001f812a501010034006,
  0xfc0950008080])) (.tip (readGen [0x44002] 3 131
  [0xb001f811c00101015003f025470202029007e0488e040405000fc0951c080809c01f812a501010134006,
  0xfc08e1208080]))) (.fork (.tip (readGen [0x447151224006] 5 133
  [0x7e04700040407800fc09528080805a01f812a441010070003])) (.tip (readGen [0x9224470e2a54008] 4
  132 [0x20811c0010101c8041025488202037008204a94040406d00fc0911208080ac01f81220010100f0005]))))
  (.fork (.fork (.tip (readGen [0x111c38a951224008] 6 134 [0x20812a501010074001])) (.tip
  (readGen [0x5470e1244006] 5 133 [0x8204889040407400fc08e0008080bc01f812a501010174003])))
  (.tip (readGen [0x548911c24006] 5 133
  [0x7e0488e040404200fc09528080807a01f8122241010070003])))))) (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [0x24002] 1 129
  [0x2081220010100d8041025470202010008204889040400e01040911c080801001f812a50101000c005])) (.tip
  (readGen [0x151c24004] 6 134 [0x20812a50101010c001]))) (.fork (.tip (readGen
  [0x111c24004] 4 132
  [0x1f811c0010101c0041025400202037007e04a89040402c01040952808080460208122241010068005])) (.tip
  (readGen [0x5470e2244006] 3 131
  [0xd4020811c00101019803f0254a0202031808204a91040405200fc0951c08080a001f81120010100a0006,
  0x1040951208080])))) (.fork (.fork (.tip (readGen [0xe2a548911224008] 4 132
  [0x7e04709040403c01040911c0808054020812a50101004c003])) (.tip (readGen [0x151c44004] 4 132
  [0x1f81222410101c803f02544820202e008204700040405601040952808080a602081120010100a8005]))) (.fork
  (.tip (readGen [0x44702] 3 131
  [0x1f812a00101019804102440020202a008204700040405000fc0952808080660208112001010088005])) (.tip
  (readGen [0x547092244006] 5 133
  [0x7e04a91040407400fc0952808080e601f8122001010108003]))))) (.fork (.fork (.fork (.tip
  (readGen [0x548911c24006] 3 131
  [0xd8020811c001010128041025488202011008204889040401600fc08e12080802401f812a50101002c006,
  0xfc0910008080])) (.tip (readGen [0x91c38a952244008] 4 132
  [0x2081223810101c8041025488202038007e04889040405a010409528080809601f811c0010100f0005]))) (.fork
  (.tip (readGen [0x547111224006] 5 133
  [0x7e04889040404200fc09528080805601f811c241010070003])) (.tip (readGen [0x92a5470e2244008] 4
  132 [0xe4020812a3810101c003f023800202037008204a94040406b01040911208080b801f812a001010100007,
  0x7e04a89040407601040952208080])))) (.fork (.fork (.tip (readGen [0x4470e1224006] 5 133
  [0x8204a80040405e00fc09512080803801f812a50101006c003])) (.tip (readGen [0x38a951244006] 5
  133 [0x8204a91040407800fc0952808080b6020811c001010070003]))) (.tip (readGen [0x111c24004]
  4 132
  [0x1f812a0010101b803f025470202020008204a91040403c010409528080807601f8122241010068005]))))) (.fork
  (.fork (.fork (.fork (.tip (readGen [0x112a54704] 2 130
  [0x1f812a00101018804102440020201a007e04a8e040403200fc089000808018020812a50101001c005])) (.tip
  (readGen [0x38a952244006] 3 131
  [0x1f812a44101014003f024470202027008204709040404a00fc09528080808e01f8112001010048005]))) (.fork
  (.tip (readGen [0x547111224006] 3 131
  [0x9c01f812a4410100a003f0254a0202013807e04a89040401800fc08e12080802c0208122381010048007,
  0x7e04480040405200fc0890008080])) (.tip (readGen [0x111c54004] 4 132
  [0x1f811c0010101d8041025448202037008204a94040406700fc0952208080ac01f81120010100b0005])))) (.fork
  (.fork (.tip (readGen [0x111c38a951224008] 4 132
  [0xac01f81222410100f0041025488202016008204709040402a00fc095120808034020812a50101005c007,
  0x8204700040405a00fc0890008080])) (.tip (readGen [0x4470e2a54006] 5 133
  [0x7e04a89040405e00fc0952808080ae0208112001010070003]))) (.fork (.tip (readGen [0x92244004]
  2 130 [0x1f812a3810101a0041024448202026007e0488e0404048010408e000808070020812a5010100dc005]))
  (.tip (readGen [0x5470e2244006] 5 133
  [0x8204709040407800fc0952808080ee020812a2410101d0003]))))) (.fork (.fork (.fork (.tip
  (readGen [0x111224004] 2 130
  [0x1f8112001010130041025470202013007e04709040401401040911c0808020020812a50101003c005])) (.tip
  (readGen [0x151c44004] 4 132
  [0x20812a4410101d8041024448202039007e04709040405a010409528080809e01f81120010100a8005]))) (.fork
  (.tip (readGen [0x44002] 1 129
  [0xc001f812238101011003f02444820201b007e04700040403000fc09528080805e01f8112001010038006,
  0xfc0951c08080])) (.tip (readGen [0x447092a54006] 5 133
  [0x8204700040407400fc0952808080de01f8122241010178003])))) (.fork (.fork (.tip (readGen
  [0x54702] 1 129
  [0x20812200101018003f024470202012007e04480040402000fc09528080803e020812a441010018005])) (.tip
  (readGen [0x111c384892a54008] 6 134 [0x20812a50101017c001]))) (.tip (readGen
  [0x92244a951c38008] 4 132 [0x7e04a8004040720104091000808080020812a5010100fc003]))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x54a02] 1 129
  [0x41024400202017808204a0e040401f01040911c080800a020811200101000c004])) (.tip (readGen
  [0x112850a951c24008] 6 134 [0xfc0940008080ea01f812844101010c002]))) (.fork (.tip (readGen
  [0x50a951c24006] 3 131 [0x41024400202034807e04889040402700fc09422080801a01f812238101002c004]))
  (.tip (readGen [0x50a951c44006] 3 131
  [0xd2020811c001010194041025088202031807e0488e040404700fc09400080806a01f811200101009c006,
  0x1040911208080])))) (.fork (.fork (.tip (readGen [0x1528388911224008] 4 132
  [0x1f811200101014403f02384820201d808204a0e040402900fc08e12080804601f812844101004c005])) (.tip
  (readGen [0x54a0e2244006] 5 133 [0xfc0941c08080ee020811c2410101c4002]))) (.fork (.tip
  (readGen [0x54a111c38006] 3 131
  [0xca020811c00101013403f02444820201c808204a0e040403501040910008080660208112001010054006,
  0xfc0940008080])) (.tip (readGen [0x15282470e2244008] 6 134
  [0x1040941208080f202081283810101d4002]))))) (.fork (.fork (.fork (.tip (readGen
  [0x54a111c24006] 3 131
  [0x9201f81220010100e404102444820200a807e04709040401101040941c080801a020812844101002c006,
  0x10408e0008080])) (.tip (readGen [0x15282470e2244008] 4 132
  [0x2081283810101ac03f02444820202c807e04709040405100fc09422080809601f811c0010100ec005]))) (.fork
  (.tip (readGen [0x50a951c38891122400a] 5 133
  [0x3f02240020203b807e04a09040404100fc08e12080805a02081284410100ac004])) (.tip (readGen
  [0x142a547092244008] 4 132
  [0xda01f81284410101ac03f024448202029807e04889040404f01040911c080809601f81280010100fc006,
  0xfc08e0008080])))) (.fork (.fork (.tip (readGen [0x44a142a5470e122400a] 5 133
  [0x4102500020202e808204889040404100fc094120808056020812838101006c004])) (.tip (readGen
  [0x54a0e1244006] 5 133 [0x3f024448202038808204a0e040405d01040941208080b6020811c00101006c004])))
  (.fork (.tip (readGen [0x1528248911c38008] 4 132
  [0x3f025000202036808204889040405500fc0941c080807e01f81220010100ec004])) (.tip (readGen
  [0x50a95122470e224400a] 7 135 [])))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0x152844704] 2 130
  [0x20811c001010114041024400202018808204a11040402500fc08900080801201f812838101001c005])) (.tip
  (readGen [0x54a0e2244006] 3 131
  [0xc601f8122381010134041023848202024808204a11040404700fc08e00080806601f8112001010044006,
  0xfc0941c08080]))) (.fork (.tip (readGen [0x50a952244706] 3 131
  [0x41024400202032807e04700040404700fc094220808066020811200101002c004])) (.tip (readGen
  [0x111c38a142a54008] 4 132
  [0x2081222410101b403f025088202033808204a00040405500fc08e00080809e01f811200101005c005])))) (.fork
  (.fork (.tip (readGen [0x15284470e1224008] 4 132
  [0xb2020811200101015403f02444820201d807e04889040402300fc0941c080803201f812824101005c006,
  0x10408e0008080])) (.tip (readGen [0x54a111c38006] 5 133
  [0xfc0940008080ae01f811200101006c002]))) (.fork (.tip (readGen [0x112850a951c38008] 4 132
  [0x4102507020202a808204a00040405300fc09112080807e0208112001010064004])) (.tip (readGen
  [0x24a142a5470e224400a] 7 135 []))))) (.fork (.fork (.fork (.tip (readGen
  [0x112850a951c24008] 4 132
  [0x1f81280010101ac03f02440020201f808204a09040402900fc0941c08080460208122241010064005])) (.tip
  (readGen [0x152844004] 4 132
  [0x1f811c24101016403f02380020202a807e04a0e040405300fc0911c08080a201f812838101013c005]))) (.fork
  (.tip (readGen [0x111c50a951224008] 6 134 [0xfc08e0008080f201f8128441010074002])) (.tip
  (readGen [0x248911c38a142a5400a] 5 133
  [0x41023800202039808204a11040406f00fc0911208080ae01f81220010100f4004])))) (.fork (.fork (.tip
  (readGen [0x4470e2850a95122400a] 7 135 [])) (.tip (readGen [0x142a5470e1244008] 6
  134 [0x1040911208080ea01f811c00101017c002]))) (.tip (readGen [0x142a548911c24008] 6 134
  [0xfc0911c080808601f8122241010074002])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x152824004] 2 130
  [0x4102440020201b808204a0e0404021010409112080801e0208122381010024004])) (.tip (readGen
  [0x50a951c24006] 7 135 []))) (.fork (.tip (readGen [0x54a111c24006] 5 133
  [0x3f023800202038808204a00040406f00fc09412080805a020812224101006c004])) (.tip (readGen
  [0x142a5470e2244008] 4 132
  [0x2081282410101ac041023800202033808204a11040405300fc0941c08080a201f81120010100a4005])))) (.fork
  (.fork (.tip (readGen [0x38a142a54891122400a] 5 133
  [0xfc08e12080807a02081223810100ac002])) (.tip (readGen [0x50a951c44006] 5 133
  [0x3f024448202039807e04a09040405d010408e0008080ae02081120010100ac004]))) (.fork (.tip
  (readGen [0x152844704] 4 132
  [0x3f0250002020338082048800404055010408e0008080a2020811200101008c004])) (.tip (readGen
  [0x142a547092244008] 6 134 [0xfc0942208080ea01f812200101010c002]))))) (.fork (.fork (.fork
  (.tip (readGen [0x142a548911c24008] 4 132
  [0x1f81220010101b4041023800202025808204a110404023010409112080802e01f811c24101004c005])) (.tip
  (readGen [0x2470e2850a95224400a] 5 133
  [0x41024470202039808204a11040407100fc0911208080b601f811c0010100f4004]))) (.fork (.tip
  (readGen [0x142a547111224008] 6 134 [0xfc09112080808601f811c241010074002])) (.tip
  (readGen [0x24a142a5470e224400a] 5 133
  [0xee02081284410101cc041025070202038807e04700040406f01040911208080ba01f8128001010104006,
  0xfc0941208080])))) (.fork (.fork (.tip (readGen [0x15284470e1224008] 6 134
  [0x1040940008080be01f8128241010074002])) (.tip (readGen [0xe2850a951244008] 6 134
  [0x1040942208080f2020811c001010074002]))) (.tip (readGen [0x54a111c24006] 5 133
  [0x3f025000202037807e04a0e0404041010409422080807a01f812224101006c004]))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0x44a142a54706] 3 131
  [0x3f025000202031808204880040403500fc0941c080806601f8112001010034004])) (.tip (readGen
  [0xe2850a952244008] 4 132
  [0x3f025088202028807e0488e040404f010408e12080809601f811200101004c004]))) (.fork (.tip
  (readGen [0x142a547111224008] 4 132
  [0xa601f811200101013c03f025088202014807e04a09040401900fc08e12080802e020812238101004c006,
  0xfc0890008080])) (.tip (readGen [0x447142a54006] 5 133
  [0x3f02380020203b808204a09040406f00fc0942208080ae01f81120010100b4004])))) (.fork (.fork (.tip
  (readGen [0x4470e2850a95122400a] 5 133
  [0xb601f811200101015c03f02444820201e808204a11040402d010408e12080805601f812824101006c006,
  0x10408e0008080])) (.tip (readGen [0x111c38a142a54008] 6 134
  [0xfc0941208080be0208112001010074002]))) (.fork (.tip (readGen [0x54a092244006] 3 131
  [0x3f025070202034808204889040404d00fc0911c0808092020811c0010100e4004])) (.tip (readGen
  [0x142a5470e2244008] 6 134 [0x10408e1208080f202081282410101d4002]))))) (.fork (.fork (.fork
  (.tip (readGen [0x54a111224006] 3 131
  [0x3f022400202026808204a0e040402700fc08e12080802a0208122381010044004])) (.tip (readGen
  [0x50a951c44006] 5 133 [0x4102508820203b808204889040407300fc08e1208080b601f81120010100ac004])))
  (.fork (.tip (readGen [0x152844004] 2 130
  [0x1f812838101018403f024470202022807e04889040403700fc08e00080806201f811200101003c005])) (.tip
  (readGen [0x111c24a142a54008] 6 134 [0x10408e0008080ea01f812224101017c002])))) (.fork
  (.fork (.tip (readGen [0x142a54704] 2 130
  [0x41024400202030807e0488e040402500fc089000808042020812844101001c004])) (.tip (readGen
  [0x4470e1224a142a5400a] 7 135 []))) (.tip (readGen [0x248912850a951c3800a] 5 133
  [0xfc0940008080e60208122001010104002]))))))))

/-- The kept slots of step 11. -/
noncomputable def step11Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 0 1 [])) (.tip (readKept 195 1 []))) (.tip (readKept 100 1 [0x1f812e441010000001])))
  (.fork (.fork (.tip (readKept 47 1 [])) (.tip (readKept 243 1
  [0x10408e00080801a01f8122241010014002]))) (.tip (readKept 143 1 [0x20812e541010004001])))) (.fork
  (.fork (.fork (.tip (readKept 21 1 [0x20812e541010094001])) (.tip (readKept 218 1
  [0x7e04700040402300fc0800078002]))) (.tip (readKept 120 1 [0x20812e3810100ac001]))) (.fork (.fork
  (.tip (readKept 74 1 [])) (.tip (readKept 263 1 []))) (.tip (readKept 173 1
  [0x208112001010050001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 11 1
  [0x20812e44101004c001])) (.tip (readKept 208 1 []))) (.tip (readKept 110 1 []))) (.fork (.fork
  (.tip (readKept 58 1 [0x1f812e241010000001])) (.tip (readKept 253 1 [0x1f8122001010004001])))
  (.tip (readKept 159 1 [0x1f812e441010084001])))) (.fork (.fork (.fork (.tip (readKept 34 1 []))
  (.tip (readKept 232 1 []))) (.tip (readKept 130 1 [0x20812e541010030001]))) (.fork (.tip (readKept
  87 1 [0x208122381010020001])) (.tip (readKept 184 1 [])))))) (.fork (.fork (.fork (.fork (.fork
  (.tip (readKept 5 1 [])) (.tip (readKept 202 1 []))) (.tip (readKept 105 1 []))) (.fork (.fork
  (.tip (readKept 54 1 [0x20812e241010050001])) (.tip (readKept 247 1
  [0x1040911c080801a01f8122241010018002]))) (.tip (readKept 150 1 [0x1f812e441010068001])))) (.fork
  (.fork (.fork (.tip (readKept 29 1 [])) (.tip (readKept 224 1 []))) (.tip (readKept 125 1 [])))
  (.fork (.tip (readKept 78 1 [0x7e0488e040400a00fc080001c002])) (.tip (readKept 177 1 [])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 16 1 [])) (.tip (readKept 214 1 []))) (.tip (readKept
  114 1 []))) (.fork (.fork (.tip (readKept 68 1 [0x1f812238101004c001])) (.tip (readKept 258 1
  [0x20812a441010088001]))) (.tip (readKept 166 1 [])))) (.fork (.fork (.fork (.tip (readKept 42 1
  [])) (.tip (readKept 236 1 [0x1040800060001]))) (.tip (readKept 138 1 []))) (.fork (.tip (readKept
  91 1 [0x1f812e441010050001])) (.tip (readKept 191 1 [0x208112001010000001]))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readKept 3 1 [])) (.tip (readKept 200 1
  [0x20811c001010000001]))) (.tip (readKept 102 1 []))) (.fork (.fork (.tip (readKept 51 1
  [0x20812a2410100a0001])) (.tip (readKept 245 1 []))) (.tip (readKept 148 1 [])))) (.fork (.fork
  (.fork (.tip (readKept 26 1 [])) (.tip (readKept 222 1 [0x208122241010090001]))) (.tip (readKept
  122 1 []))) (.fork (.tip (readKept 76 1 [0x20812224101009c001])) (.tip (readKept 175 1 [])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 13 1 [])) (.tip (readKept 210 1 []))) (.tip (readKept
  112 1 []))) (.fork (.fork (.tip (readKept 64 1 [0x1040800008001])) (.tip (readKept 255 1 [])))
  (.tip (readKept 161 1 [0x20812e541010084001])))) (.fork (.fork (.fork (.tip (readKept 36 1
  [0x1f812e441010020001])) (.tip (readKept 234 1 [0x41024448202011008204889040401b01040800058003])))
  (.tip (readKept 135 1 []))) (.fork (.tip (readKept 89 1 [])) (.tip (readKept 187 1
  [0xfc0800040001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 8 1 [])) (.tip (readKept
  205 1 [0x20812a241010014001]))) (.tip (readKept 108 1 []))) (.fork (.fork (.tip (readKept 56 1
  [])) (.tip (readKept 249 1 [0xfc0800058001]))) (.tip (readKept 156 1 [])))) (.fork (.fork (.fork
  (.tip (readKept 32 1 [])) (.tip (readKept 227 1 [0xfc080003c001]))) (.tip (readKept 127 1
  [0x1040800064001]))) (.fork (.tip (readKept 83 1 [0x1040800038001])) (.tip (readKept 182 1
  [0x1f8112001010050001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 19 1
  [0x1f812e441010094001])) (.tip (readKept 216 1 [0x7e0400054020811c001010070002]))) (.tip (readKept
  117 1 []))) (.fork (.fork (.tip (readKept 70 1 [])) (.tip (readKept 261 1 []))) (.tip (readKept
  168 1 [])))) (.fork (.fork (.fork (.tip (readKept 45 1 [])) (.tip (readKept 241 1 []))) (.tip
  (readKept 140 1 [0x7e04880040400d0104080000c002]))) (.fork (.tip (readKept 97 1
  [0x20812a44101009c001])) (.tip (readKept 193 1 [])))))))) (.fork (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readKept 1 1 [])) (.tip (readKept 197 1 []))) (.tip (readKept 101 1 [])))
  (.fork (.fork (.tip (readKept 50 1 [0xfc08e1208080280208122241010030002])) (.tip (readKept 244 1
  []))) (.tip (readKept 147 1 [])))) (.fork (.fork (.fork (.tip (readKept 25 1
  [0x1f812a441010048001])) (.tip (readKept 219 1 []))) (.tip (readKept 121 1 []))) (.fork (.fork
  (.tip (readKept 75 1 [])) (.tip (readKept 265 1 []))) (.tip (readKept 174 1 []))))) (.fork (.fork
  (.fork (.fork (.tip (readKept 12 1 [0x1f812a441010028001])) (.tip (readKept 209 1
  [0x104080002c001]))) (.tip (readKept 111 1 [0x1f8122001010070001]))) (.fork (.fork (.tip (readKept
  60 1 [0x20812e541010000001])) (.tip (readKept 254 1 [0x20812a441010034001]))) (.tip (readKept 160
  1 [0x1040800080001])))) (.fork (.fork (.fork (.tip (readKept 35 1 [0x1040800044001])) (.tip
  (readKept 233 1 []))) (.tip (readKept 134 1 []))) (.fork (.tip (readKept 88 1 [])) (.tip (readKept
  186 1 [])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 7 1 [])) (.tip (readKept 204 1
  []))) (.tip (readKept 106 1 []))) (.fork (.fork (.tip (readKept 55 1 [])) (.tip (readKept 248 1
  []))) (.tip (readKept 152 1 [0x20812e541010068001])))) (.fork (.fork (.fork (.tip (readKept 30 1
  [])) (.tip (readKept 226 1 []))) (.tip (readKept 126 1 []))) (.fork (.tip (readKept 79 1
  [0x20812e54101004c001])) (.tip (readKept 179 1 []))))) (.fork (.fork (.fork (.fork (.tip (readKept
  17 1 [])) (.tip (readKept 215 1 []))) (.tip (readKept 116 1 []))) (.fork (.fork (.tip (readKept 69
  1 [0xfc0800010001])) (.tip (readKept 259 1 []))) (.tip (readKept 167 1
  [0x41020002a010408000a4002])))) (.fork (.fork (.fork (.tip (readKept 43 1 [])) (.tip (readKept 237
  1 [0x20812e541010090001]))) (.tip (readKept 139 1 []))) (.fork (.tip (readKept 93 1
  [0x20812e541010050001])) (.tip (readKept 192 1 []))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readKept 4 1 [])) (.tip (readKept 201 1 [0x1f812a24101006c001]))) (.tip (readKept 104 1
  []))) (.fork (.fork (.tip (readKept 52 1 [])) (.tip (readKept 246 1 []))) (.tip (readKept 149 1
  [0x104080005c001])))) (.fork (.fork (.fork (.tip (readKept 28 1 [])) (.tip (readKept 223 1
  [0x20812a441010070001]))) (.tip (readKept 124 1 [0x1f812e001010090001]))) (.fork (.tip (readKept
  77 1 [])) (.tip (readKept 176 1 [0x208122381010088001]))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 15 1 [])) (.tip (readKept 213 1 [0xfc0911208080560208122381010068002]))) (.tip (readKept
  113 1 [0x1f812a00101008c001]))) (.fork (.fork (.tip (readKept 65 1 [])) (.tip (readKept 257 1
  []))) (.tip (readKept 165 1 [])))) (.fork (.fork (.fork (.tip (readKept 38 1
  [0x20812e541010020001])) (.tip (readKept 235 1 []))) (.tip (readKept 137 1 []))) (.fork (.tip
  (readKept 90 1 [0x4102384820201380820448004040220104080007c003])) (.tip (readKept 188 1 []))))))
  (.fork (.fork (.fork (.fork (.fork (.tip (readKept 9 1 [])) (.tip (readKept 206 1 []))) (.tip
  (readKept 109 1 []))) (.fork (.fork (.tip (readKept 57 1 [0x8204000120208112001010014002])) (.tip
  (readKept 250 1 []))) (.tip (readKept 157 1 [])))) (.fork (.fork (.fork (.tip (readKept 33 1 []))
  (.tip (readKept 228 1 [0x20812e5410100ac001]))) (.tip (readKept 128 1 [0x1f812e441010030001])))
  (.fork (.tip (readKept 84 1 [])) (.tip (readKept 183 1 []))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 20 1 [0x82040003a0208122381010048002])) (.tip (readKept 217 1 []))) (.tip (readKept 118
  1 []))) (.fork (.fork (.tip (readKept 73 1 [0xfc0910008080560208122381010094002])) (.tip (readKept
  262 1 [0x1f812a441010018001]))) (.tip (readKept 170 1 [])))) (.fork (.fork (.fork (.tip (readKept
  46 1 [0x7e04709040402801040800098002])) (.tip (readKept 242 1 []))) (.tip (readKept 141 1
  [0x1f812e441010004001]))) (.fork (.tip (readKept 98 1 [])) (.tip (readKept 194 1
  [0x8204709040401b01040800054002])))))))))

/-- The pivots of step 11. -/
noncomputable def step11Pivots : Store Pivot :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 61 63 1
  (-1) [] [])) (.tip (readPivot 158 163 1 (-1) [] [0x1102fc0800288001]))) (.tip (readPivot 185 190 1
  (-1) [] [0x2fc08002f4001]))) (.fork (.fork (.tip (readPivot 39 41 1 (-1) [] [])) (.tip (readPivot
  85 53 1 (-1) [] [0xfc08e120808060020812238101009c002]))) (.tip (readPivot 123 239 1 (-1) []
  [0x2fc08003b8001])))) (.fork (.fork (.fork (.tip (readPivot 6 72 1 1 [] [0xe0304080011c001]))
  (.tip (readPivot 238 240 1 (-1) [] [0x820470004040fb00fc09112080817a01f812200101020c003]))) (.tip
  (readPivot 94 96 1 1 [] [0xfc09112080812001f811c2410100f4002]))) (.fork (.tip (readPivot 131 133 1
  1 [] [0xfc0911c080812001f81222410100f4002])) (.tip (readPivot 220 225 1 (-1) []
  [0x2081222410103b8001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 2 67 1 1 []
  [0xe03040800108001])) (.tip (readPivot 171 260 1 1 []
  [0x820488904040fb00fc08e12080818c01f8112001010178003]))) (.tip (readPivot 71 27 1 (-1) []
  [0x1040910008081ca01f8122241010154002]))) (.fork (.fork (.tip (readPivot 66 14 1 1 []
  [0xfc0911c08080a001f811200101011c002])) (.tip (readPivot 178 181 1 1 [] [0x15030408002d0001])))
  (.tip (readPivot 153 155 1 1 [] [0x1f811200101009c001])))) (.fork (.fork (.fork (.tip (readPivot
  198 264 1 1 [] [])) (.tip (readPivot 44 49 1 (-1) [] [0x902fc08000c0001]))) (.tip (readPivot 136
  252 1 (-1) [] [0x2fc08003ec001]))) (.fork (.tip (readPivot 31 86 1 1 [] [0xe03040800154001]))
  (.tip (readPivot 107 221 1 (-1) [] [0x2fc0800370001])))))) (.fork (.fork (.fork (.fork (.fork
  (.tip (readPivot 144 146 1 (-1) [] [])) (.tip (readPivot 162 164 1 (-1) []
  [0x820488e04040fb00fc09112080818c01f811c00101020c003]))) (.tip (readPivot 37 40 1 1 []
  [0x150304080009c001]))) (.fork (.fork (.tip (readPivot 59 62 1 1 [] [0x15030408000f4001])) (.tip
  (readPivot 169 172 1 1 [] [0x15030408002ac001]))) (.tip (readPivot 129 132 1 (-1) []
  [0x1502fc080020c001])))) (.fork (.fork (.fork (.tip (readPivot 189 207 1 (-1) [] [])) (.tip
  (readPivot 22 24 1 1 [] [0x7e0488004040ee010408e00080814401f811c24101009c003]))) (.tip (readPivot
  196 199 1 (-1) [] [0x1502fc0800318001]))) (.fork (.tip (readPivot 251 256 1 (-1) []
  [0x1f8122001010240001])) (.tip (readPivot 18 23 1 1 [0x208122381010048001]
  [0x820488e000c081ca01f8122384830202a8e02fc0800058003]))))) (.fork (.fork (.fork (.fork (.tip
  (readPivot 142 145 1 1 [] [0x1503040800240001])) (.tip (readPivot 211 115 1 (-1) []
  [0x4102444820207280820470004040dc00fc0911c080813201f8112001010154004]))) (.tip (readPivot 80 82 1
  (-1) [] []))) (.fork (.fork (.tip (readPivot 103 212 1 (-1) [] [0xe02fc080034c001])) (.tip
  (readPivot 229 231 1 1 [] [0x3f023800202077007e0488904040b400fc0911208081560208122381010288004])))
  (.tip (readPivot 180 203 1 (-1) [] [0xfc0911208081f6020811c0010102f4002])))) (.fork (.fork (.fork
  (.tip (readPivot 10 81 1 1 [] [0x1103040800140001])) (.tip (readPivot 48 99 1 1 []
  [0x41023800202063007e0448004040bd00fc091120808106020811c241010178004]))) (.tip (readPivot 151 154
  1 (-1) [] [0x1502fc0800264001]))) (.fork (.tip (readPivot 119 230 1 (-1) [] [0xe02fc0800394001]))
  (.tip (readPivot 92 95 1 (-1) [] [0x1502fc0800178001])))))))

/-- The step that scans crossing 11. -/
noncomputable def step11 : Step where
  points := [20, 22]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xe2c58a04])) (.tip ([0x112c58a04]))) (.fork (.tip ([0x152c58a04])) (.tip ([0x152c58a04]))))
    (.fork (.fork (.tip ([0x112c58a04])) (.tip ([0x112c58a04]))) (.fork (.tip ([0x2c58a04])) (.tip
    ([0x112c58a04]))))) (.fork (.fork (.fork (.tip ([0x112c58a04])) (.tip ([0x112c58a04]))) (.fork
    (.tip ([0x112c58a04])) (.tip ([0x152c58a04])))) (.fork (.fork (.tip ([0x92c58a04])) (.tip
    ([0x92c58a04]))) (.fork (.tip ([0x2c58a04])) (.tip ([0x112c58a04])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x112c58a04])) (.tip ([0x112c58a04]))) (.fork (.tip ([0x152c58a04])) (.tip
    ([0x152c58a04])))) (.fork (.fork (.tip ([0x92c58a04])) (.tip ([0x2c58a04]))) (.fork (.tip
    ([0x2c58a04])) (.tip ([0x112c58a04]))))) (.fork (.fork (.fork (.tip ([0x112c58a04])) (.tip
    ([0xe2c58a04]))) (.fork (.tip ([0x112c58a04])) (.tip ([0x152c58a04])))) (.fork (.fork (.tip
    ([0x152c58a04])) (.tip ([0x92c58a04]))) (.tip ([0x152c58a04])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xe2c58a04])) (.tip ([0x152c58a04]))) (.fork (.tip ([0x112c58a04])) (.tip
    ([0x112c58a04])))) (.fork (.fork (.tip ([0x152c58a04])) (.tip ([0x152c58a04]))) (.fork (.tip
    ([0x112c58a04])) (.tip ([0x152c58a04]))))) (.fork (.fork (.fork (.tip ([0x152c58a04])) (.tip
    ([0x152c58a04]))) (.fork (.tip ([0x152c58a04])) (.tip ([0x112c58a04])))) (.fork (.fork (.tip
    ([0x92c58a04])) (.tip ([0x152c58a04]))) (.tip ([0x112c58a04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x112c58a04])) (.tip ([0x152c58a04]))) (.fork (.tip ([0x152c58a04])) (.tip
    ([0x112c58a04])))) (.fork (.fork (.tip ([0x152c58a04])) (.tip ([0x152c58a04]))) (.fork (.tip
    ([0xe2c58a04])) (.tip ([0x112c58a04]))))) (.fork (.fork (.fork (.tip ([0xe2c58a04])) (.tip
    ([0x152c58a04]))) (.fork (.tip ([0xe2c58a04])) (.tip ([0x112c58a04])))) (.fork (.fork (.tip
    ([0x152c58a04])) (.tip ([0x92c58a04]))) (.tip ([0x2c58a04]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xe2c58a04])) (.tip ([0x112c58a04]))) (.fork (.tip ([0x162c58a04])) (.tip
    ([0x162c58a04])))) (.fork (.fork (.tip ([0x112c58a04])) (.tip ([0x112c58a04]))) (.fork (.tip
    ([0x2c58a04])) (.tip ([0x112c58a04]))))) (.fork (.fork (.fork (.tip ([0x112c58a04])) (.tip
    ([0x112c58a04]))) (.fork (.tip ([0x112c58a04])) (.tip ([0x162c58a04])))) (.fork (.fork (.tip
    ([0x92c58a04])) (.tip ([0x92c58a04]))) (.fork (.tip ([0x2c58a04])) (.tip ([0x112c58a04]))))))
    (.fork (.fork (.fork (.fork (.tip ([0x112c58a04])) (.tip ([0x112c58a04]))) (.fork (.tip
    ([0x162c58a04])) (.tip ([0x162c58a04])))) (.fork (.fork (.tip ([0x92c58a04])) (.tip
    ([0x2c58a04]))) (.fork (.tip ([0x2c58a04])) (.tip ([0x112c58a04]))))) (.fork (.fork (.fork (.tip
    ([0x112c58a04])) (.tip ([0xe2c58a04]))) (.fork (.tip ([0x112c58a04])) (.tip ([0x162c58a04]))))
    (.fork (.fork (.tip ([0x162c58a04])) (.tip ([0x92c58a04]))) (.tip ([0x162c58a04])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0xe2c58a04])) (.tip ([0x162c58a04]))) (.fork (.tip
    ([0x112c58a04])) (.tip ([0x112c58a04])))) (.fork (.fork (.tip ([0x162c58a04])) (.tip
    ([0x162c58a04]))) (.fork (.tip ([0x112c58a04])) (.tip ([0x162c58a04]))))) (.fork (.fork (.fork
    (.tip ([0x162c58a04])) (.tip ([0x162c58a04]))) (.fork (.tip ([0x162c58a04])) (.tip
    ([0x112c58a04])))) (.fork (.fork (.tip ([0x92c58a04])) (.tip ([0x162c58a04]))) (.tip
    ([0x112c58a04]))))) (.fork (.fork (.fork (.fork (.tip ([0x112c58a04])) (.tip ([0x162c58a04])))
    (.fork (.tip ([0x162c58a04])) (.tip ([0x112c58a04])))) (.fork (.fork (.tip ([0x162c58a04]))
    (.tip ([0x162c58a04]))) (.fork (.tip ([0xe2c58a04])) (.tip ([0x112c58a04]))))) (.fork (.fork
    (.fork (.tip ([0xe2c58a04])) (.tip ([0x162c58a04]))) (.fork (.tip ([0xe2c58a04])) (.tip
    ([0x112c58a04])))) (.fork (.fork (.tip ([0x162c58a04])) (.tip ([0x92c58a04]))) (.tip
    ([0x2c58a04])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0xe2c5ca04]))
    (.tip ([0x112c5ca04]))) (.fork (.tip ([0x152c5ca04])) (.tip ([0x152c5ca04])))) (.fork (.fork
    (.tip ([0x112c5ca04])) (.tip ([0x112c5ca04]))) (.fork (.tip ([0x2c5ca04])) (.tip
    ([0x112c5ca04]))))) (.fork (.fork (.fork (.tip ([0x112c5ca04])) (.tip ([0x112c5ca04]))) (.fork
    (.tip ([0x112c5ca04])) (.tip ([0x152c5ca04])))) (.fork (.fork (.tip ([0x92c5ca04])) (.tip
    ([0x92c5ca04]))) (.fork (.tip ([0x2c5ca04])) (.tip ([0x112c5ca04])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x112c5ca04])) (.tip ([0x112c5ca04]))) (.fork (.tip ([0x152c5ca04])) (.tip
    ([0x152c5ca04])))) (.fork (.fork (.tip ([0x92c5ca04])) (.tip ([0x2c5ca04]))) (.fork (.tip
    ([0x2c5ca04])) (.tip ([0x112c5ca04]))))) (.fork (.fork (.fork (.tip ([0x112c5ca04])) (.tip
    ([0xe2c5ca04]))) (.fork (.tip ([0x112c5ca04])) (.tip ([0x152c5ca04])))) (.fork (.fork (.tip
    ([0x152c5ca04])) (.tip ([0x92c5ca04]))) (.tip ([0x152c5ca04])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xe2c5ca04])) (.tip ([0x152c5ca04]))) (.fork (.tip ([0x112c5ca04])) (.tip
    ([0x112c5ca04])))) (.fork (.fork (.tip ([0x152c5ca04])) (.tip ([0x152c5ca04]))) (.fork (.tip
    ([0x112c5ca04])) (.tip ([0x152c5ca04]))))) (.fork (.fork (.fork (.tip ([0x152c5ca04])) (.tip
    ([0x152c5ca04]))) (.fork (.tip ([0x152c5ca04])) (.tip ([0x112c5ca04])))) (.fork (.fork (.tip
    ([0x92c5ca04])) (.tip ([0x152c5ca04]))) (.tip ([0x112c5ca04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x112c5ca04])) (.tip ([0x152c5ca04]))) (.fork (.tip ([0x152c5ca04])) (.tip
    ([0x112c5ca04])))) (.fork (.fork (.tip ([0x152c5ca04])) (.tip ([0x152c5ca04]))) (.fork (.tip
    ([0xe2c5ca04])) (.tip ([0x112c5ca04]))))) (.fork (.fork (.fork (.tip ([0xe2c5ca04])) (.tip
    ([0x152c5ca04]))) (.fork (.tip ([0xe2c5ca04])) (.tip ([0x112c5ca04])))) (.fork (.fork (.tip
    ([0x152c5ca04])) (.tip ([0x92c5ca04]))) (.tip ([0x2c5ca04]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xe2c5ca04])) (.tip ([0x112c5ca04]))) (.fork (.tip ([0x172c5ca04])) (.tip
    ([0x172c5ca04])))) (.fork (.fork (.tip ([0x112c5ca04])) (.tip ([0x112c5ca04]))) (.fork (.tip
    ([0x2c5ca04])) (.tip ([0x112c5ca04]))))) (.fork (.fork (.fork (.tip ([0x112c5ca04])) (.tip
    ([0x112c5ca04]))) (.fork (.tip ([0x112c5ca04])) (.tip ([0x172c5ca04])))) (.fork (.fork (.tip
    ([0x92c5ca04])) (.tip ([0x92c5ca04]))) (.fork (.tip ([0x2c5ca04])) (.tip ([0x112c5ca04]))))))
    (.fork (.fork (.fork (.fork (.tip ([0x112c5ca04])) (.tip ([0x112c5ca04]))) (.fork (.tip
    ([0x172c5ca04])) (.tip ([0x172c5ca04])))) (.fork (.fork (.tip ([0x92c5ca04])) (.tip
    ([0x2c5ca04]))) (.fork (.tip ([0x2c5ca04])) (.tip ([0x112c5ca04]))))) (.fork (.fork (.fork (.tip
    ([0x112c5ca04])) (.tip ([0xe2c5ca04]))) (.fork (.tip ([0x112c5ca04])) (.tip ([0x172c5ca04]))))
    (.fork (.fork (.tip ([0x172c5ca04])) (.tip ([0x92c5ca04]))) (.tip ([0x172c5ca04])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0xe2c5ca04])) (.tip ([0x172c5ca04]))) (.fork (.tip
    ([0x112c5ca04])) (.tip ([0x112c5ca04])))) (.fork (.fork (.tip ([0x172c5ca04])) (.tip
    ([0x172c5ca04]))) (.fork (.tip ([0x112c5ca04])) (.tip ([0x172c5ca04]))))) (.fork (.fork (.fork
    (.tip ([0x172c5ca04])) (.tip ([0x172c5ca04]))) (.fork (.tip ([0x172c5ca04])) (.tip
    ([0x112c5ca04])))) (.fork (.fork (.tip ([0x92c5ca04])) (.tip ([0x172c5ca04]))) (.tip
    ([0x112c5ca04]))))) (.fork (.fork (.fork (.fork (.tip ([0x112c5ca04])) (.tip ([0x172c5ca04])))
    (.fork (.tip ([0x172c5ca04])) (.tip ([0x112c5ca04])))) (.fork (.fork (.tip ([0x172c5ca04]))
    (.tip ([0x172c5ca04]))) (.fork (.tip ([0xe2c5ca04])) (.tip ([0x112c5ca04]))))) (.fork (.fork
    (.fork (.tip ([0xe2c5ca04])) (.tip ([0x172c5ca04]))) (.fork (.tip ([0xe2c5ca04])) (.tip
    ([0x112c5ca04])))) (.fork (.fork (.tip ([0x172c5ca04])) (.tip ([0x92c5ca04]))) (.tip
    ([0x2c5ca04]))))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 138))
    (.fork (.tip 69) (.tip 209))) (.fork (.fork (.tip 33) (.tip 174)) (.fork (.tip 105) (.tip
    245)))) (.fork (.fork (.fork (.tip 16) (.tip 156)) (.fork (.tip 88) (.tip 227))) (.fork (.fork
    (.tip 51) (.tip 192)) (.fork (.tip 121) (.tip 262))))) (.fork (.fork (.fork (.fork (.tip 8)
    (.tip 147)) (.fork (.tip 78) (.tip 218))) (.fork (.fork (.tip 42) (.tip 183)) (.fork (.tip 113)
    (.tip 254)))) (.fork (.fork (.fork (.tip 25) (.tip 165)) (.fork (.tip 97) (.tip 236))) (.fork
    (.fork (.tip 59) (.tip 201)) (.tip 129))))) (.fork (.fork (.fork (.fork (.fork (.tip 4) (.tip
    142)) (.fork (.tip 74) (.tip 214))) (.fork (.fork (.tip 37) (.tip 178)) (.fork (.tip 109) (.tip
    249)))) (.fork (.fork (.fork (.tip 20) (.tip 160)) (.fork (.tip 92) (.tip 232))) (.fork (.fork
    (.tip 55) (.tip 196)) (.tip 125)))) (.fork (.fork (.fork (.fork (.tip 12) (.tip 151)) (.fork
    (.tip 83) (.tip 223))) (.fork (.fork (.tip 46) (.tip 187)) (.fork (.tip 117) (.tip 258))))
    (.fork (.fork (.fork (.tip 29) (.tip 169)) (.fork (.tip 101) (.tip 241))) (.fork (.fork (.tip
    64) (.tip 205)) (.tip 134)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 2) (.tip 140))
    (.fork (.tip 71) (.tip 211))) (.fork (.fork (.tip 35) (.tip 176)) (.fork (.tip 107) (.tip
    247)))) (.fork (.fork (.fork (.tip 18) (.tip 158)) (.fork (.tip 90) (.tip 229))) (.fork (.fork
    (.tip 53) (.tip 194)) (.fork (.tip 123) (.tip 264))))) (.fork (.fork (.fork (.fork (.tip 10)
    (.tip 149)) (.fork (.tip 80) (.tip 220))) (.fork (.fork (.tip 44) (.tip 185)) (.fork (.tip 115)
    (.tip 256)))) (.fork (.fork (.fork (.tip 27) (.tip 167)) (.fork (.tip 99) (.tip 238))) (.fork
    (.fork (.tip 61) (.tip 203)) (.tip 131))))) (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip
    144)) (.fork (.tip 76) (.tip 216))) (.fork (.fork (.tip 39) (.tip 180)) (.fork (.tip 111) (.tip
    251)))) (.fork (.fork (.fork (.tip 22) (.tip 162)) (.fork (.tip 94) (.tip 234))) (.fork (.fork
    (.tip 57) (.tip 198)) (.tip 127)))) (.fork (.fork (.fork (.fork (.tip 14) (.tip 153)) (.fork
    (.tip 85) (.tip 225))) (.fork (.fork (.tip 48) (.tip 189)) (.fork (.tip 119) (.tip 260))))
    (.fork (.fork (.fork (.tip 31) (.tip 171)) (.fork (.tip 103) (.tip 243))) (.fork (.fork (.tip
    66) (.tip 207)) (.tip 136))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1) (.tip
    139)) (.fork (.tip 70) (.tip 210))) (.fork (.fork (.tip 34) (.tip 175)) (.fork (.tip 106) (.tip
    246)))) (.fork (.fork (.fork (.tip 17) (.tip 157)) (.fork (.tip 89) (.tip 228))) (.fork (.fork
    (.tip 52) (.tip 193)) (.fork (.tip 122) (.tip 263))))) (.fork (.fork (.fork (.fork (.tip 9)
    (.tip 148)) (.fork (.tip 79) (.tip 219))) (.fork (.fork (.tip 43) (.tip 184)) (.fork (.tip 114)
    (.tip 255)))) (.fork (.fork (.fork (.tip 26) (.tip 166)) (.fork (.tip 98) (.tip 237))) (.fork
    (.fork (.tip 60) (.tip 202)) (.tip 130))))) (.fork (.fork (.fork (.fork (.fork (.tip 5) (.tip
    143)) (.fork (.tip 75) (.tip 215))) (.fork (.fork (.tip 38) (.tip 179)) (.fork (.tip 110) (.tip
    250)))) (.fork (.fork (.fork (.tip 21) (.tip 161)) (.fork (.tip 93) (.tip 233))) (.fork (.fork
    (.tip 56) (.tip 197)) (.tip 126)))) (.fork (.fork (.fork (.fork (.tip 13) (.tip 152)) (.fork
    (.tip 84) (.tip 224))) (.fork (.fork (.tip 47) (.tip 188)) (.fork (.tip 118) (.tip 259))))
    (.fork (.fork (.fork (.tip 30) (.tip 170)) (.fork (.tip 102) (.tip 242))) (.fork (.fork (.tip
    65) (.tip 206)) (.tip 135)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip 141))
    (.fork (.tip 73) (.tip 213))) (.fork (.fork (.tip 36) (.tip 177)) (.fork (.tip 108) (.tip
    248)))) (.fork (.fork (.fork (.tip 19) (.tip 159)) (.fork (.tip 91) (.tip 231))) (.fork (.fork
    (.tip 54) (.tip 195)) (.fork (.tip 124) (.tip 265))))) (.fork (.fork (.fork (.fork (.tip 11)
    (.tip 150)) (.fork (.tip 82) (.tip 222))) (.fork (.fork (.tip 45) (.tip 186)) (.fork (.tip 116)
    (.tip 257)))) (.fork (.fork (.fork (.tip 28) (.tip 168)) (.fork (.tip 100) (.tip 240))) (.fork
    (.fork (.tip 63) (.tip 204)) (.tip 133))))) (.fork (.fork (.fork (.fork (.fork (.tip 7) (.tip
    146)) (.fork (.tip 77) (.tip 217))) (.fork (.fork (.tip 41) (.tip 182)) (.fork (.tip 112) (.tip
    253)))) (.fork (.fork (.fork (.tip 24) (.tip 164)) (.fork (.tip 96) (.tip 235))) (.fork (.fork
    (.tip 58) (.tip 200)) (.tip 128)))) (.fork (.fork (.fork (.fork (.tip 15) (.tip 155)) (.fork
    (.tip 87) (.tip 226))) (.fork (.fork (.tip 50) (.tip 191)) (.fork (.tip 120) (.tip 261))))
    (.fork (.fork (.fork (.tip 32) (.tip 173)) (.fork (.tip 104) (.tip 244))) (.fork (.fork (.tip
    68) (.tip 208)) (.tip 137)))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 0) (.tip 3744)) (.tip 1904)) (.fork (.tip 960) (.tip 2816))) (.fork (.fork (.tip 496)
    (.tip 2368)) (.fork (.tip 1392) (.tip 3280)))) (.fork (.fork (.fork (.tip 256) (.tip 2144))
    (.fork (.tip 1184) (.tip 3056))) (.fork (.fork (.tip 736) (.tip 2592)) (.fork (.tip 1648) (.tip
    3504))))) (.fork (.fork (.fork (.fork (.fork (.tip 128) (.tip 3872)) (.tip 2016)) (.fork (.tip
    1057) (.tip 2928))) (.fork (.fork (.tip 609) (.tip 2480)) (.fork (.tip 1520) (.tip 3392))))
    (.fork (.fork (.fork (.tip 368) (.tip 2256)) (.fork (.tip 1280) (.tip 3168))) (.fork (.fork
    (.tip 848) (.tip 2704)) (.fork (.tip 1776) (.tip 3632)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 64) (.tip 3808)) (.tip 1953)) (.fork (.tip 1008) (.tip 2880))) (.fork (.fork (.tip
    560) (.tip 2416)) (.fork (.tip 1456) (.tip 3344)))) (.fork (.fork (.fork (.tip 320) (.tip 2192))
    (.fork (.tip 1232) (.tip 3105))) (.fork (.fork (.tip 784) (.tip 2656)) (.fork (.tip 1712) (.tip
    3568))))) (.fork (.fork (.fork (.fork (.tip 192) (.tip 2080)) (.fork (.tip 1120) (.tip 2992)))
    (.fork (.fork (.tip 672) (.tip 2529)) (.fork (.tip 1584) (.tip 3456)))) (.fork (.fork (.fork
    (.tip 432) (.tip 2304)) (.fork (.tip 1344) (.tip 3232))) (.fork (.fork (.tip 912) (.tip 2768))
    (.fork (.tip 1840) (.tip 3681))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 32)
    (.tip 3776)) (.tip 1936)) (.fork (.tip 992) (.tip 2848))) (.fork (.fork (.tip 528) (.tip 2400))
    (.fork (.tip 1424) (.tip 3312)))) (.fork (.fork (.fork (.tip 288) (.tip 2160)) (.fork (.tip
    1200) (.tip 3088))) (.fork (.fork (.tip 752) (.tip 2624)) (.fork (.tip 1680) (.tip 3536)))))
    (.fork (.fork (.fork (.fork (.tip 160) (.tip 2048)) (.fork (.tip 1088) (.tip 2960))) (.fork
    (.fork (.tip 640) (.tip 2512)) (.fork (.tip 1552) (.tip 3424)))) (.fork (.fork (.fork (.tip 400)
    (.tip 2273)) (.fork (.tip 1312) (.tip 3200))) (.fork (.fork (.tip 880) (.tip 2736)) (.fork (.tip
    1808) (.tip 3664)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 96) (.tip 3840)) (.tip
    1984)) (.fork (.tip 1040) (.tip 2912))) (.fork (.fork (.tip 592) (.tip 2448)) (.fork (.tip 1488)
    (.tip 3361)))) (.fork (.fork (.fork (.tip 352) (.tip 2224)) (.fork (.tip 1249) (.tip 3136)))
    (.fork (.fork (.tip 816) (.tip 2672)) (.fork (.tip 1744) (.tip 3600))))) (.fork (.fork (.fork
    (.fork (.tip 224) (.tip 2112)) (.fork (.tip 1152) (.tip 3024))) (.fork (.fork (.tip 704) (.tip
    2560)) (.fork (.tip 1616) (.tip 3488)))) (.fork (.fork (.fork (.tip 464) (.tip 2336)) (.fork
    (.tip 1376) (.tip 3248))) (.fork (.fork (.tip 929) (.tip 2785)) (.fork (.tip 1872) (.tip
    3712)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 3760))
    (.tip 1920)) (.fork (.tip 976) (.tip 2832))) (.fork (.fork (.tip 512) (.tip 2384)) (.fork (.tip
    1408) (.tip 3296)))) (.fork (.fork (.fork (.tip 272) (.tip 2145)) (.fork (.tip 1185) (.tip
    3072))) (.fork (.fork (.tip 737) (.tip 2608)) (.fork (.tip 1664) (.tip 3520))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 144) (.tip 3888)) (.tip 2032)) (.fork (.tip 1072) (.tip 2944)))
    (.fork (.fork (.tip 624) (.tip 2496)) (.fork (.tip 1536) (.tip 3408)))) (.fork (.fork (.fork
    (.tip 384) (.tip 2272)) (.fork (.tip 1296) (.tip 3184))) (.fork (.fork (.tip 864) (.tip 2720))
    (.fork (.tip 1792) (.tip 3648)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 80) (.tip
    3824)) (.tip 1968)) (.fork (.tip 1024) (.tip 2896))) (.fork (.fork (.tip 576) (.tip 2432))
    (.fork (.tip 1472) (.tip 3360)))) (.fork (.fork (.fork (.tip 336) (.tip 2208)) (.fork (.tip
    1248) (.tip 3120))) (.fork (.fork (.tip 800) (.tip 2657)) (.fork (.tip 1728) (.tip 3584)))))
    (.fork (.fork (.fork (.fork (.tip 208) (.tip 2096)) (.fork (.tip 1136) (.tip 3008))) (.fork
    (.fork (.tip 688) (.tip 2544)) (.fork (.tip 1600) (.tip 3472)))) (.fork (.fork (.fork (.tip 448)
    (.tip 2320)) (.fork (.tip 1360) (.tip 3233))) (.fork (.fork (.tip 928) (.tip 2784)) (.fork (.tip
    1856) (.tip 3696))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 48) (.tip 3792))
    (.tip 1952)) (.fork (.tip 993) (.tip 2864))) (.fork (.fork (.tip 544) (.tip 2401)) (.fork (.tip
    1440) (.tip 3328)))) (.fork (.fork (.fork (.tip 304) (.tip 2176)) (.fork (.tip 1216) (.tip
    3104))) (.fork (.fork (.tip 768) (.tip 2640)) (.fork (.tip 1696) (.tip 3552))))) (.fork (.fork
    (.fork (.fork (.tip 176) (.tip 2064)) (.fork (.tip 1104) (.tip 2976))) (.fork (.fork (.tip 656)
    (.tip 2528)) (.fork (.tip 1568) (.tip 3440)))) (.fork (.fork (.fork (.tip 416) (.tip 2288))
    (.fork (.tip 1328) (.tip 3216))) (.fork (.fork (.tip 896) (.tip 2752)) (.fork (.tip 1824) (.tip
    3680)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 112) (.tip 3856)) (.tip 2000)) (.fork
    (.tip 1056) (.tip 2913))) (.fork (.fork (.tip 608) (.tip 2464)) (.fork (.tip 1504) (.tip
    3376)))) (.fork (.fork (.fork (.tip 353) (.tip 2240)) (.fork (.tip 1264) (.tip 3152))) (.fork
    (.fork (.tip 832) (.tip 2688)) (.fork (.tip 1760) (.tip 3616))))) (.fork (.fork (.fork (.fork
    (.tip 240) (.tip 2128)) (.fork (.tip 1168) (.tip 3040))) (.fork (.fork (.tip 720) (.tip 2576))
    (.fork (.tip 1632) (.tip 3489)))) (.fork (.fork (.fork (.tip 480) (.tip 2352)) (.fork (.tip
    1377) (.tip 3264))) (.fork (.fork (.tip 944) (.tip 2800)) (.fork (.tip 1888) (.tip 3728)))))))))
    σ)
  numSlots := 266
  kept := Store.get step11Kept
  numPivots := 44
  pivot := Store.get step11Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    0) (.tip 41)) (.tip 261)) (.fork (.tip 126) (.tip 375))) (.fork (.fork (.tip 66) (.tip 315))
    (.fork (.tip 62) (.tip 444)))) (.fork (.fork (.fork (.tip 36) (.tip 4)) (.fork (.tip 58) (.tip
    408))) (.fork (.fork (.tip 118) (.tip 345)) (.fork (.tip 222) (.tip 110))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 18) (.tip 20)) (.tip 67)) (.fork (.tip 14) (.tip 390))) (.fork (.fork
    (.tip 53) (.tip 330)) (.fork (.tip 201) (.tip 456)))) (.fork (.fork (.fork (.tip 113) (.tip
    303)) (.fork (.tip 171) (.tip 426))) (.fork (.fork (.tip 114) (.tip 360)) (.fork (.tip 240)
    (.tip 495)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip 104)) (.tip 77)) (.fork
    (.tip 132) (.tip 64))) (.fork (.fork (.tip 78) (.tip 101)) (.fork (.tip 192) (.tip 453))))
    (.fork (.fork (.fork (.tip 45) (.tip 294)) (.fork (.tip 165) (.tip 35))) (.fork (.fork (.tip
    105) (.tip 82)) (.fork (.tip 231) (.tip 483))))) (.fork (.fork (.fork (.fork (.tip 27) (.tip
    282)) (.fork (.tip 150) (.tip 399))) (.fork (.fork (.tip 115) (.tip 125)) (.fork (.tip 210)
    (.tip 468)))) (.fork (.fork (.fork (.tip 57) (.tip 306)) (.fork (.tip 94) (.tip 85))) (.fork
    (.fork (.tip 123) (.tip 369)) (.fork (.tip 249) (.tip 68))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 7) (.tip 516)) (.tip 264)) (.fork (.tip 31) (.tip 381))) (.fork
    (.fork (.tip 72) (.tip 100)) (.fork (.tip 189) (.tip 447)))) (.fork (.fork (.fork (.tip 88)
    (.tip 5)) (.fork (.tip 59) (.tip 414))) (.fork (.fork (.tip 99) (.tip 127)) (.fork (.tip 228)
    (.tip 477))))) (.fork (.fork (.fork (.fork (.tip 22) (.tip 276)) (.fork (.tip 144) (.tip 396)))
    (.fork (.fork (.tip 84) (.tip 333)) (.fork (.tip 207) (.tip 462)))) (.fork (.fork (.fork (.tip
    54) (.tip 71)) (.fork (.tip 177) (.tip 432))) (.fork (.fork (.tip 120) (.tip 363)) (.fork (.tip
    246) (.tip 501)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 13) (.tip 525)) (.tip 267))
    (.fork (.tip 138) (.tip 19))) (.fork (.fork (.tip 81) (.tip 324)) (.fork (.tip 198) (.tip 47))))
    (.fork (.fork (.fork (.tip 112) (.tip 300)) (.fork (.tip 44) (.tip 420))) (.fork (.fork (.tip
    108) (.tip 354)) (.fork (.tip 237) (.tip 489))))) (.fork (.fork (.fork (.fork (.tip 32) (.tip
    10)) (.fork (.tip 156) (.tip 405))) (.fork (.fork (.tip 93) (.tip 339)) (.fork (.tip 216) (.tip
    109)))) (.fork (.fork (.fork (.tip 63) (.tip 97)) (.fork (.tip 61) (.tip 438))) (.fork (.fork
    (.tip 29) (.tip 50)) (.fork (.tip 255) (.tip 507)))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 3) (.tip 513)) (.tip 76)) (.fork (.tip 129) (.tip 378))) (.fork
    (.fork (.tip 69) (.tip 318)) (.fork (.tip 186) (.tip 86)))) (.fork (.fork (.fork (.tip 39) (.tip
    11)) (.fork (.tip 23) (.tip 411))) (.fork (.fork (.tip 116) (.tip 348)) (.fork (.tip 225) (.tip
    474))))) (.fork (.fork (.fork (.fork (.fork (.tip 21) (.tip 531)) (.tip 273)) (.fork (.tip 141)
    (.tip 393))) (.fork (.fork (.tip 26) (.tip 124)) (.fork (.tip 204) (.tip 459)))) (.fork (.fork
    (.fork (.tip 51) (.tip 79)) (.fork (.tip 174) (.tip 429))) (.fork (.fork (.tip 117) (.tip 49))
    (.fork (.tip 243) (.tip 498)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 12) (.tip
    522)) (.tip 38)) (.fork (.tip 135) (.tip 387))) (.fork (.fork (.tip 52) (.tip 321)) (.fork (.tip
    195) (.tip 130)))) (.fork (.fork (.fork (.tip 48) (.tip 297)) (.fork (.tip 121) (.tip 417)))
    (.fork (.fork (.tip 122) (.tip 128)) (.fork (.tip 234) (.tip 486))))) (.fork (.fork (.fork
    (.fork (.tip 30) (.tip 285)) (.fork (.tip 153) (.tip 402))) (.fork (.fork (.tip 90) (.tip 336))
    (.fork (.tip 213) (.tip 471)))) (.fork (.fork (.fork (.tip 60) (.tip 309)) (.fork (.tip 183)
    (.tip 92))) (.fork (.fork (.tip 1) (.tip 16)) (.fork (.tip 252) (.tip 504))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip 519)) (.tip 37)) (.fork (.tip 8) (.tip 384)))
    (.fork (.fork (.tip 75) (.tip 98)) (.fork (.tip 119) (.tip 450)))) (.fork (.fork (.fork (.tip
    42) (.tip 291)) (.fork (.tip 162) (.tip 106))) (.fork (.fork (.tip 102) (.tip 351)) (.fork (.tip
    107) (.tip 480))))) (.fork (.fork (.fork (.fork (.tip 24) (.tip 279)) (.fork (.tip 147) (.tip
    83))) (.fork (.fork (.tip 87) (.tip 103)) (.fork (.tip 91) (.tip 465)))) (.fork (.fork (.fork
    (.tip 56) (.tip 80)) (.fork (.tip 180) (.tip 435))) (.fork (.fork (.tip 28) (.tip 366)) (.fork
    (.tip 73) (.tip 40)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 528)) (.tip
    270)) (.fork (.tip 55) (.tip 65))) (.fork (.fork (.tip 25) (.tip 327)) (.fork (.tip 34) (.tip
    131)))) (.fork (.fork (.fork (.tip 89) (.tip 70)) (.fork (.tip 168) (.tip 423))) (.fork (.fork
    (.tip 111) (.tip 357)) (.fork (.tip 46) (.tip 492))))) (.fork (.fork (.fork (.fork (.tip 33)
    (.tip 288)) (.fork (.tip 159) (.tip 17))) (.fork (.fork (.tip 96) (.tip 342)) (.fork (.tip 219)
    (.tip 74)))) (.fork (.fork (.fork (.tip 43) (.tip 312)) (.fork (.tip 95) (.tip 441))) (.fork
    (.fork (.tip 2) (.tip 372)) (.fork (.tip 258) (.tip 510))))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x192e50b2f2a68a2722587211270010])) (.tip ([0x192e50b272a68a1622bc71c1284010]))) (.fork (.tip
    ([0x192e50b162a68a2722bc71c1284010])) (.tip ([0x192e50b162a68a1c22bc721129c010])))) (.fork
    (.fork (.tip ([0x192e50b2f2a68a1622707271284010])) (.tip ([0x192e50b2f2a68a162270721129c010])))
    (.fork (.tip ([0x192e50b2f2a68a1c229c7211258010])) (.tip
    ([0x192e50b2f2a68a16228471c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x192e50b2f2a68a16229c71c1284010])) (.tip ([0x192e50b2f2a68a16228471c129c010]))) (.fork (.tip
    ([0x192e50b1c2a68a1622bc7271284010])) (.tip ([0x192e50b162a68a2122bc71c129c010])))) (.fork
    (.fork (.tip ([0x192e50b272a68a1c22bc7161284010])) (.tip ([0x192e50b2f2a68a1c2284716129c010])))
    (.fork (.tip ([0x192e50b2f2a68a21229c71c1258010])) (.tip
    ([0x192e50b1c2a68a16228472f129c010])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x192e50b2f2a68a16229c7211270010])) (.tip ([0x192e50b2f2a68a162270721129c010]))) (.fork (.tip
    ([0x192e50b162a68a2f229c7211270010])) (.tip ([0x192e50b162a68a1c229c72112bc010])))) (.fork
    (.fork (.tip ([0x192e50b2f2a68a1c229c7161284010])) (.tip ([0x192e50b2f2a68a1c229c7211258010])))
    (.fork (.tip ([0x192e50b272a68a1c22bc7211258010])) (.tip
    ([0x192e50b212a68a1622bc71c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x192e50b272a68a1622bc71c1284010])) (.tip ([0x192e50b2f2a68a1c2258721129c010]))) (.fork (.tip
    ([0x192e50b1c2a68a16229c72f1284010])) (.tip ([0x192e50b162a68a21229c71c12bc010])))) (.fork
    (.fork (.tip ([0x192e50b162a68a1c229c72f1284010])) (.tip ([0x192e50b212a68a1c22bc716129c010])))
    (.tip ([0x192e50b162a68a2f229c71c1284010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x192e50b2f2a68a27225871c1284010])) (.tip ([0x192e50b162a68a2722bc71c1284010]))) (.fork (.tip
    ([0x192e50b2f2a68a16229c71c1284010])) (.tip ([0x192e50b1c2a68a1622bc721129c010])))) (.fork
    (.fork (.tip ([0x192e50b162a68a2f22707271284010])) (.tip ([0x192e50b162a68a1c22bc721129c010])))
    (.fork (.tip ([0x192e50b2f2a68a16229c7211270010])) (.tip
    ([0x192e50b162a68a2122bc71c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x192e50b162a68a2f229c71c1284010])) (.tip ([0x192e50b162a68a2f228471c129c010]))) (.fork (.tip
    ([0x192e50b162a68a1c22bc7271284010])) (.tip ([0x192e50b212a68a1622bc71c129c010])))) (.fork
    (.fork (.tip ([0x192e50b2f2a68a1c229c7161284010])) (.tip ([0x192e50b162a68a1c228472f129c010])))
    (.tip ([0x192e50b2f2a68a16229c71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x192e50b272a68a1622bc7211270010])) (.tip ([0x192e50b162a68a2f2270721129c010]))) (.fork (.tip
    ([0x192e50b162a68a1c22bc7271284010])) (.tip ([0x192e50b1c2a68a16229c72112bc010])))) (.fork
    (.fork (.tip ([0x192e50b162a68a1c229c72f1284010])) (.tip ([0x192e50b162a68a1c229c72112bc010])))
    (.fork (.tip ([0x192e50b2f2a68a21225871c129c010])) (.tip
    ([0x192e50b1c2a68a1622bc721129c010]))))) (.fork (.fork (.fork (.tip
    ([0x192e50b2f2a68a1c22587271284010])) (.tip ([0x192e50b162a68a1c22bc721129c010]))) (.fork (.tip
    ([0x192e50b2f2a68a1c2258721129c010])) (.tip ([0x192e50b212a68a16229c71c12bc010])))) (.fork
    (.fork (.tip ([0x192e50b162a68a2722bc7211270010])) (.tip ([0x192e50b212a68a1c229c71612bc010])))
    (.tip ([0x192e50b272a68a2122bc71c1258010]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x192e50b1a2abca2722587211270010])) (.tip ([0x192e50b1a2a9ca1622bc71c1284010]))) (.fork (.tip
    ([0x192e50b1a2a58a2722bc71c1284010])) (.tip ([0x192e50b1a2a58a1c22bc721129c010])))) (.fork
    (.fork (.tip ([0x192e50b1a2abca1622707271284010])) (.tip ([0x192e50b1a2abca162270721129c010])))
    (.fork (.tip ([0x192e50b1a2abca1c229c7211258010])) (.tip
    ([0x192e50b1a2abca16228471c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x192e50b1a2abca16229c71c1284010])) (.tip ([0x192e50b1a2abca16228471c129c010]))) (.fork (.tip
    ([0x192e50b1a2a70a1622bc7271284010])) (.tip ([0x192e50b1a2a58a2122bc71c129c010])))) (.fork
    (.fork (.tip ([0x192e50b1a2a9ca1c22bc7161284010])) (.tip ([0x192e50b1a2abca1c2284716129c010])))
    (.fork (.tip ([0x192e50b1a2abca21229c71c1258010])) (.tip
    ([0x192e50b1a2a70a16228472f129c010])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x192e50b1a2abca16229c7211270010])) (.tip ([0x192e50b1a2abca162270721129c010]))) (.fork (.tip
    ([0x192e50b1a2a58a2f229c7211270010])) (.tip ([0x192e50b1a2a58a1c229c72112bc010])))) (.fork
    (.fork (.tip ([0x192e50b1a2abca1c229c7161284010])) (.tip ([0x192e50b1a2abca1c229c7211258010])))
    (.fork (.tip ([0x192e50b1a2a9ca1c22bc7211258010])) (.tip
    ([0x192e50b1a2a84a1622bc71c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x192e50b1a2a9ca1622bc71c1284010])) (.tip ([0x192e50b1a2abca1c2258721129c010]))) (.fork (.tip
    ([0x192e50b1a2a70a16229c72f1284010])) (.tip ([0x192e50b1a2a58a21229c71c12bc010])))) (.fork
    (.fork (.tip ([0x192e50b1a2a58a1c229c72f1284010])) (.tip ([0x192e50b1a2a84a1c22bc716129c010])))
    (.tip ([0x192e50b1a2a58a2f229c71c1284010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x192e50b1a2abca27225871c1284010])) (.tip ([0x192e50b1a2a58a2722bc71c1284010]))) (.fork (.tip
    ([0x192e50b1a2abca16229c71c1284010])) (.tip ([0x192e50b1a2a70a1622bc721129c010])))) (.fork
    (.fork (.tip ([0x192e50b1a2a58a2f22707271284010])) (.tip ([0x192e50b1a2a58a1c22bc721129c010])))
    (.fork (.tip ([0x192e50b1a2abca16229c7211270010])) (.tip
    ([0x192e50b1a2a58a2122bc71c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x192e50b1a2a58a2f229c71c1284010])) (.tip ([0x192e50b1a2a58a2f228471c129c010]))) (.fork (.tip
    ([0x192e50b1a2a58a1c22bc7271284010])) (.tip ([0x192e50b1a2a84a1622bc71c129c010])))) (.fork
    (.fork (.tip ([0x192e50b1a2abca1c229c7161284010])) (.tip ([0x192e50b1a2a58a1c228472f129c010])))
    (.tip ([0x192e50b1a2abca16229c71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x192e50b1a2a9ca1622bc7211270010])) (.tip ([0x192e50b1a2a58a2f2270721129c010]))) (.fork (.tip
    ([0x192e50b1a2a58a1c22bc7271284010])) (.tip ([0x192e50b1a2a70a16229c72112bc010])))) (.fork
    (.fork (.tip ([0x192e50b1a2a58a1c229c72f1284010])) (.tip ([0x192e50b1a2a58a1c229c72112bc010])))
    (.fork (.tip ([0x192e50b1a2abca21225871c129c010])) (.tip
    ([0x192e50b1a2a70a1622bc721129c010]))))) (.fork (.fork (.fork (.tip
    ([0x192e50b1a2abca1c22587271284010])) (.tip ([0x192e50b1a2a58a1c22bc721129c010]))) (.fork (.tip
    ([0x192e50b1a2abca1c2258721129c010])) (.tip ([0x192e50b1a2a84a16229c71c12bc010])))) (.fork
    (.fork (.tip ([0x192e50b1a2a58a2722bc7211270010])) (.tip ([0x192e50b1a2a84a1c229c71612bc010])))
    (.tip ([0x192e50b1a2a9ca2122bc71c1258010])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x142e64b2f2a68a2722587211270010])) (.tip ([0x142e64b272a68a1622bc71c1284010])))
    (.fork (.tip ([0x142e64b162a68a2722bc71c1284010])) (.tip ([0x142e64b162a68a1c22bc721129c010]))))
    (.fork (.fork (.tip ([0x142e64b2f2a68a1622707271284010])) (.tip
    ([0x142e64b2f2a68a162270721129c010]))) (.fork (.tip ([0x142e64b2f2a68a1c229c7211258010])) (.tip
    ([0x142e64b2f2a68a16228471c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x142e64b2f2a68a16229c71c1284010])) (.tip ([0x142e64b2f2a68a16228471c129c010]))) (.fork (.tip
    ([0x142e64b1c2a68a1622bc7271284010])) (.tip ([0x142e64b162a68a2122bc71c129c010])))) (.fork
    (.fork (.tip ([0x142e64b272a68a1c22bc7161284010])) (.tip ([0x142e64b2f2a68a1c2284716129c010])))
    (.fork (.tip ([0x142e64b2f2a68a21229c71c1258010])) (.tip
    ([0x142e64b1c2a68a16228472f129c010])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x142e64b2f2a68a16229c7211270010])) (.tip ([0x142e64b2f2a68a162270721129c010]))) (.fork (.tip
    ([0x142e64b162a68a2f229c7211270010])) (.tip ([0x142e64b162a68a1c229c72112bc010])))) (.fork
    (.fork (.tip ([0x142e64b2f2a68a1c229c7161284010])) (.tip ([0x142e64b2f2a68a1c229c7211258010])))
    (.fork (.tip ([0x142e64b272a68a1c22bc7211258010])) (.tip
    ([0x142e64b212a68a1622bc71c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x142e64b272a68a1622bc71c1284010])) (.tip ([0x142e64b2f2a68a1c2258721129c010]))) (.fork (.tip
    ([0x142e64b1c2a68a16229c72f1284010])) (.tip ([0x142e64b162a68a21229c71c12bc010])))) (.fork
    (.fork (.tip ([0x142e64b162a68a1c229c72f1284010])) (.tip ([0x142e64b212a68a1c22bc716129c010])))
    (.tip ([0x142e64b162a68a2f229c71c1284010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x142e64b2f2a68a27225871c1284010])) (.tip ([0x142e64b162a68a2722bc71c1284010]))) (.fork (.tip
    ([0x142e64b2f2a68a16229c71c1284010])) (.tip ([0x142e64b1c2a68a1622bc721129c010])))) (.fork
    (.fork (.tip ([0x142e64b162a68a2f22707271284010])) (.tip ([0x142e64b162a68a1c22bc721129c010])))
    (.fork (.tip ([0x142e64b2f2a68a16229c7211270010])) (.tip
    ([0x142e64b162a68a2122bc71c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x142e64b162a68a2f229c71c1284010])) (.tip ([0x142e64b162a68a2f228471c129c010]))) (.fork (.tip
    ([0x142e64b162a68a1c22bc7271284010])) (.tip ([0x142e64b212a68a1622bc71c129c010])))) (.fork
    (.fork (.tip ([0x142e64b2f2a68a1c229c7161284010])) (.tip ([0x142e64b162a68a1c228472f129c010])))
    (.tip ([0x142e64b2f2a68a16229c71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x142e64b272a68a1622bc7211270010])) (.tip ([0x142e64b162a68a2f2270721129c010]))) (.fork (.tip
    ([0x142e64b162a68a1c22bc7271284010])) (.tip ([0x142e64b1c2a68a16229c72112bc010])))) (.fork
    (.fork (.tip ([0x142e64b162a68a1c229c72f1284010])) (.tip ([0x142e64b162a68a1c229c72112bc010])))
    (.fork (.tip ([0x142e64b2f2a68a21225871c129c010])) (.tip
    ([0x142e64b1c2a68a1622bc721129c010]))))) (.fork (.fork (.fork (.tip
    ([0x142e64b2f2a68a1c22587271284010])) (.tip ([0x142e64b162a68a1c22bc721129c010]))) (.fork (.tip
    ([0x142e64b2f2a68a1c2258721129c010])) (.tip ([0x142e64b212a68a16229c71c12bc010])))) (.fork
    (.fork (.tip ([0x142e64b162a68a2722bc7211270010])) (.tip ([0x142e64b212a68a1c229c71612bc010])))
    (.tip ([0x142e64b272a68a2122bc71c1258010]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x142e64b1a2abca2722587211270010])) (.tip ([0x142e64b1a2a9ca1622bc71c1284010]))) (.fork (.tip
    ([0x142e64b1a2a58a2722bc71c1284010])) (.tip ([0x142e64b1a2a58a1c22bc721129c010])))) (.fork
    (.fork (.tip ([0x142e64b1a2abca1622707271284010])) (.tip ([0x142e64b1a2abca162270721129c010])))
    (.fork (.tip ([0x142e64b1a2abca1c229c7211258010])) (.tip
    ([0x142e64b1a2abca16228471c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x142e64b1a2abca16229c71c1284010])) (.tip ([0x142e64b1a2abca16228471c129c010]))) (.fork (.tip
    ([0x142e64b1a2a70a1622bc7271284010])) (.tip ([0x142e64b1a2a58a2122bc71c129c010])))) (.fork
    (.fork (.tip ([0x142e64b1a2a9ca1c22bc7161284010])) (.tip ([0x142e64b1a2abca1c2284716129c010])))
    (.fork (.tip ([0x142e64b1a2abca21229c71c1258010])) (.tip
    ([0x142e64b1a2a70a16228472f129c010])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x142e64b1a2abca16229c7211270010])) (.tip ([0x142e64b1a2abca162270721129c010]))) (.fork (.tip
    ([0x142e64b1a2a58a2f229c7211270010])) (.tip ([0x142e64b1a2a58a1c229c72112bc010])))) (.fork
    (.fork (.tip ([0x142e64b1a2abca1c229c7161284010])) (.tip ([0x142e64b1a2abca1c229c7211258010])))
    (.fork (.tip ([0x142e64b1a2a9ca1c22bc7211258010])) (.tip
    ([0x142e64b1a2a84a1622bc71c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x142e64b1a2a9ca1622bc71c1284010])) (.tip ([0x142e64b1a2abca1c2258721129c010]))) (.fork (.tip
    ([0x142e64b1a2a70a16229c72f1284010])) (.tip ([0x142e64b1a2a58a21229c71c12bc010])))) (.fork
    (.fork (.tip ([0x142e64b1a2a58a1c229c72f1284010])) (.tip ([0x142e64b1a2a84a1c22bc716129c010])))
    (.tip ([0x142e64b1a2a58a2f229c71c1284010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x142e64b1a2abca27225871c1284010])) (.tip ([0x142e64b1a2a58a2722bc71c1284010]))) (.fork (.tip
    ([0x142e64b1a2abca16229c71c1284010])) (.tip ([0x142e64b1a2a70a1622bc721129c010])))) (.fork
    (.fork (.tip ([0x142e64b1a2a58a2f22707271284010])) (.tip ([0x142e64b1a2a58a1c22bc721129c010])))
    (.fork (.tip ([0x142e64b1a2abca16229c7211270010])) (.tip
    ([0x142e64b1a2a58a2122bc71c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x142e64b1a2a58a2f229c71c1284010])) (.tip ([0x142e64b1a2a58a2f228471c129c010]))) (.fork (.tip
    ([0x142e64b1a2a58a1c22bc7271284010])) (.tip ([0x142e64b1a2a84a1622bc71c129c010])))) (.fork
    (.fork (.tip ([0x142e64b1a2abca1c229c7161284010])) (.tip ([0x142e64b1a2a58a1c228472f129c010])))
    (.tip ([0x142e64b1a2abca16229c71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x142e64b1a2a9ca1622bc7211270010])) (.tip ([0x142e64b1a2a58a2f2270721129c010]))) (.fork (.tip
    ([0x142e64b1a2a58a1c22bc7271284010])) (.tip ([0x142e64b1a2a70a16229c72112bc010])))) (.fork
    (.fork (.tip ([0x142e64b1a2a58a1c229c72f1284010])) (.tip ([0x142e64b1a2a58a1c229c72112bc010])))
    (.fork (.tip ([0x142e64b1a2abca21225871c129c010])) (.tip
    ([0x142e64b1a2a70a1622bc721129c010]))))) (.fork (.fork (.fork (.tip
    ([0x142e64b1a2abca1c22587271284010])) (.tip ([0x142e64b1a2a58a1c22bc721129c010]))) (.fork (.tip
    ([0x142e64b1a2abca1c2258721129c010])) (.tip ([0x142e64b1a2a84a16229c71c12bc010])))) (.fork
    (.fork (.tip ([0x142e64b1a2a58a2722bc7211270010])) (.tip ([0x142e64b1a2a84a1c229c71612bc010])))
    (.tip ([0x142e64b1a2a9ca2122bc71c1258010]))))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x192ebcaa72268721127000c])) (.tip ([0x2f2e68a9c2284719129c00c]))) (.tip
    ([0x1c2e68a99229c72f128400c]))) (.fork (.fork (.tip ([0x1a2e64a9c229c72f128400c])) (.tip
    ([0x192e68aa1229c71c12bc00c]))) (.tip ([0x1a2e64aa722bc71c128400c])))) (.fork (.fork (.fork
    (.tip ([0x1a2e64aaf229c71c128400c])) (.tip ([0x192e68a9c229c72112bc00c]))) (.tip
    ([0x2f2e68aa1226471c129c00c]))) (.fork (.fork (.tip ([0x192ebca9a229c71c128400c])) (.tip
    ([0x1a2e70a99228472f129c00c]))) (.tip ([0x192e68a9c22bc721129c00c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2f2e68a99229c721127000c])) (.tip ([0x212e68a9c229c71912bc00c]))) (.tip
    ([0x1a2ebca99229c721127000c]))) (.fork (.fork (.tip ([0x2f2e68a9c229c719128400c])) (.tip
    ([0x192e68aa122bc71c129c00c]))) (.tip ([0x2f2e68a99228471c129c00c])))) (.fork (.fork (.fork
    (.tip ([0x1a2ebca992270727128400c])) (.tip ([0x192e84a9a22bc71c129c00c]))) (.tip
    ([0x1a2e64aaf229c71c128400c]))) (.fork (.tip ([0x192e68a9c22bc727128400c])) (.tip
    ([0x1a2ebca9c229c721126400c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1a2ebcaa7226471c128400c])) (.tip ([0x1a2e84a9c22bc719129c00c]))) (.tip
    ([0x192ebca9c229c721126800c]))) (.fork (.fork (.tip ([0x272e68a9c22bc719128400c])) (.tip
    ([0x192e68aaf228471c129c00c]))) (.tip ([0x2f2e68a992270721129c00c])))) (.fork (.fork (.fork
    (.tip ([0x192ebca9c2268727128400c])) (.tip ([0x1a2e70a99229c72112bc00c]))) (.tip
    ([0x192ebca9a229c71c128400c]))) (.fork (.tip ([0x192e68aaf229c721127000c])) (.tip
    ([0x2f2e68a992270721129c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x192ebca9a229c71c128400c])) (.tip ([0x192e70a9a22bc721129c00c]))) (.tip
    ([0x1a2e9ca9c22bc721126400c]))) (.fork (.fork (.tip ([0x192e68aa722bc721127000c])) (.tip
    ([0x192e70a9a22bc721129c00c]))) (.tip ([0x1a2ebca9c2264721129c00c])))) (.fork (.fork (.fork
    (.tip ([0x192ebca9c229c71a128400c])) (.tip ([0x192e68aa1229c71c12bc00c]))) (.tip
    ([0x192e9ca9a22bc71c128400c]))) (.fork (.tip ([0x1c2e68a9922bc727128400c])) (.tip
    ([0x192e68a9c229c72112bc00c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2f2e68aa72264721127000c])) (.tip ([0x192e68a9c228472f129c00c]))) (.tip
    ([0x1a2ebca9c2264721129c00c]))) (.fork (.fork (.tip ([0x192e9ca9c22bc71a128400c])) (.tip
    ([0x192ebca9a228471c129c00c]))) (.tip ([0x1a2ebca992270721129c00c])))) (.fork (.fork (.fork
    (.tip ([0x1a2e9ca9922bc71c128400c])) (.tip ([0x192e68a9c229c72112bc00c]))) (.tip
    ([0x1a2ebcaa1229c71c126400c]))) (.fork (.tip ([0x192e68aaf229c71c128400c])) (.tip
    ([0x1a2ebca992270721129c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1a2e9ca9922bc721127000c])) (.tip ([0x1a2e64a9c22bc721129c00c]))) (.tip
    ([0x2f2e68a99229c721127000c]))) (.fork (.fork (.tip ([0x192e68aa722bc721127000c])) (.tip
    ([0x1a2e84a9922bc71c129c00c]))) (.tip ([0x1a2e64aaf228471c129c00c])))) (.fork (.fork (.fork
    (.tip ([0x2f2e68a992270727128400c])) (.tip ([0x192e68aa122bc71c129c00c]))) (.tip
    ([0x1a2e9caa122bc71c126400c]))) (.fork (.tip ([0x1a2e70a9922bc727128400c])) (.tip
    ([0x192e68a9c229c72112bc00c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x192ebca9a229c721127000c])) (.tip ([0x192e84a9c229c71a12bc00c]))) (.tip
    ([0x2f2e68a9c229c721126400c]))) (.fork (.fork (.tip ([0x1a2ebca9c229c719128400c])) (.tip
    ([0x192e68aa122bc71c129c00c]))) (.tip ([0x192ebca9a228471c129c00c])))) (.fork (.fork (.fork
    (.tip ([0x2f2e68a9c2264727128400c])) (.tip ([0x192e68aa122bc71c129c00c]))) (.tip
    ([0x192e68aaf229c71c128400c]))) (.fork (.tip ([0x192e68a9c22bc727128400c])) (.tip
    ([0x192e68a9c22bc721129c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2f2e68a99229c71c128400c])) (.tip ([0x192e68a9c22bc721129c00c]))) (.tip
    ([0x192ebcaa1226871c129c00c]))) (.fork (.fork (.tip ([0x1a2e64aa722bc71c128400c])) (.tip
    ([0x1c2e68a9922bc721129c00c]))) (.tip ([0x2f2e68a9c2264721129c00c])))) (.fork (.fork (.fork
    (.tip ([0x2f2e68a9c229c719128400c])) (.tip ([0x192e84a9a229c71c12bc00c]))) (.tip
    ([0x192e68aa722bc71c128400c]))) (.fork (.tip ([0x192e70a9a229c72f128400c])) (.tip
    ([0x1a2ebca9c2284719129c00c])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1a2ebcaa72264721127000c])) (.tip ([0x1a2e64a9c228472f129c00c]))) (.tip
    ([0x192ebca9c2268721129c00c]))) (.fork (.fork (.tip ([0x192e68a9c229c72f128400c])) (.tip
    ([0x212e68a99229c71c12bc00c]))) (.tip ([0x192ebca9a2270721129c00c])))) (.fork (.fork (.fork
    (.tip ([0x192e9ca9a22bc71c128400c])) (.tip ([0x1a2e64a9c229c72112bc00c]))) (.tip
    ([0x192ebcaa1229c71c126800c]))) (.fork (.fork (.tip ([0x1a2ebca99229c71c128400c])) (.tip
    ([0x1c2e68a99228472f129c00c]))) (.tip ([0x192ebca9a2270721129c00c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x192e9ca9a22bc721127000c])) (.tip ([0x192e68a9c22bc721129c00c]))) (.tip
    ([0x192e68aaf229c721127000c]))) (.fork (.fork (.tip ([0x1a2e64a9c229c72f128400c])) (.tip
    ([0x192e84a9a22bc71c129c00c]))) (.tip ([0x192e68aaf228471c129c00c])))) (.fork (.fork (.fork
    (.tip ([0x192e68aaf2270727128400c])) (.tip ([0x1a2e84a9922bc71c129c00c]))) (.tip
    ([0x192e9caa122bc71c126800c]))) (.fork (.tip ([0x192e70a9a22bc727128400c])) (.tip
    ([0x2f2e68a9c229c721126400c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2f2e68aa7226471c128400c])) (.tip ([0x212e68a9c22bc719129c00c]))) (.tip
    ([0x1a2ebca9c229c721126400c]))) (.fork (.fork (.tip ([0x192ebca9c229c71a128400c])) (.tip
    ([0x2f2e68a99228471c129c00c]))) (.tip ([0x1a2e64aaf2270721129c00c])))) (.fork (.fork (.fork
    (.tip ([0x1a2ebca9c2264727128400c])) (.tip ([0x1c2e68a99229c72112bc00c]))) (.tip
    ([0x1a2ebca99229c71c128400c]))) (.fork (.tip ([0x1a2e64aaf229c721127000c])) (.tip
    ([0x1a2e64a9c22bc721129c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1a2ebca99229c71c128400c])) (.tip ([0x1a2e70a9922bc721129c00c]))) (.tip
    ([0x272e68a9c22bc721126400c]))) (.fork (.fork (.tip ([0x192e68aa722bc71c128400c])) (.tip
    ([0x1a2e70a9922bc721129c00c]))) (.tip ([0x192e68a9c22bc721129c00c])))) (.fork (.fork (.fork
    (.tip ([0x1a2ebca9c229c719128400c])) (.tip ([0x1a2e64aa1229c71c12bc00c]))) (.tip
    ([0x1a2e9ca9922bc71c128400c]))) (.fork (.tip ([0x1a2e64a9c22bc727128400c])) (.tip
    ([0x192ebca9c228471a129c00c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x192ebcaa7226871c128400c])) (.tip ([0x192e84a9c22bc71a129c00c]))) (.tip
    ([0x2f2e68a9c2264721129c00c]))) (.fork (.fork (.tip ([0x1a2e9ca9c22bc719128400c])) (.tip
    ([0x1a2ebca99228471c129c00c]))) (.tip ([0x192e68aaf2270721129c00c])))) (.fork (.fork (.fork
    (.tip ([0x272e68a9922bc71c128400c])) (.tip ([0x192e70a9a229c72112bc00c]))) (.tip
    ([0x2f2e68aa1229c71c126400c]))) (.fork (.tip ([0x2f2e68a99229c71c128400c])) (.tip
    ([0x192e68aaf2270721129c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x272e68a9922bc721127000c])) (.tip ([0x192e68a9c22bc721129c00c]))) (.tip
    ([0x192e9ca9c22bc721126800c]))) (.fork (.fork (.tip ([0x1a2e64aa722bc721127000c])) (.tip
    ([0x212e68a9922bc71c129c00c]))) (.tip ([0x192ebca9c2268721129c00c])))) (.fork (.fork (.fork
    (.tip ([0x1a2e64aaf2270727128400c])) (.tip ([0x212e68a9922bc71c129c00c]))) (.tip
    ([0x272e68aa122bc71c126400c]))) (.fork (.tip ([0x192e68a9c22bc727128400c])) (.tip
    ([0x1a2e64a9c229c72112bc00c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1a2ebca99229c721127000c])) (.tip ([0x1a2e84a9c229c71912bc00c]))) (.tip
    ([0x192ebca9a229c721127000c]))) (.fork (.fork (.tip ([0x192e68a9c229c72f128400c])) (.tip
    ([0x1a2e64aa122bc71c129c00c]))) (.tip ([0x1a2ebca99228471c129c00c])))) (.fork (.fork (.fork
    (.tip ([0x192ebca9a2270727128400c])) (.tip ([0x1a2e64aa122bc71c129c00c]))) (.tip
    ([0x2f2e68a99229c71c128400c]))) (.fork (.tip ([0x1a2e64a9c22bc727128400c])) (.tip
    ([0x192ebca9c229c721126800c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x192e68aaf229c71c128400c])) (.tip ([0x1c2e68a9922bc721129c00c]))) (.tip
    ([0x1a2ebcaa1226471c129c00c]))) (.fork (.fork (.tip ([0x192e68aa722bc71c128400c])) (.tip
    ([0x192e70a9a228472f129c00c]))) (.tip ([0x1a2e64a9c22bc721129c00c])))) (.fork (.fork (.fork
    (.tip ([0x192e68a9c229c72f128400c])) (.tip ([0x1a2e84a99229c71c12bc00c]))) (.tip
    ([0x272e68a9922bc71c128400c]))) (.fork (.tip ([0x1a2e70a99229c72f128400c])) (.tip
    ([0x192e68a9c228472f129c00c]))))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x192e68a9c229c72f128400c])) (.tip ([0x192e68aaf228471c129c00c]))) (.tip
    ([0x192e68a9c229c72112bc00c]))) (.fork (.fork (.tip ([0x192e68aaf2270727128400c])) (.tip
    ([0x192e68a9c22bc727128400c]))) (.tip ([0x192e68aa1229c71c12bc00c])))) (.fork (.fork (.fork
    (.tip ([0x192e68aa722bc71c128400c])) (.tip ([0x192e68aa1229c71c12bc00c]))) (.tip
    ([0x192e68a9c22bc727128400c]))) (.fork (.tip ([0x192e68aaf229c71c128400c])) (.tip
    ([0x192e68a9c229c72112bc00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x192e68aa722bc721127000c])) (.tip ([0x192e68a9c22bc721129c00c]))) (.tip
    ([0x192e68aa722bc71c128400c]))) (.fork (.fork (.tip ([0x192e68aa722bc721127000c])) (.tip
    ([0x192e68a9c22bc721129c00c]))) (.tip ([0x192e68aaf2270721129c00c])))) (.fork (.fork (.fork
    (.tip ([0x192e68a9c228472f129c00c])) (.tip ([0x192e68a9c229c72f128400c]))) (.tip
    ([0x192e68aa122bc71c129c00c]))) (.fork (.tip ([0x192e68a9c22bc727128400c])) (.tip
    ([0x192e68a9c229c72112bc00c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x192e68aa722bc71c128400c])) (.tip ([0x192e68aaf228471c129c00c]))) (.tip
    ([0x192e68aaf2270727128400c]))) (.fork (.fork (.tip ([0x192e68a9c229c72f128400c])) (.tip
    ([0x192e68a9c22bc721129c00c]))) (.tip ([0x192e68aaf229c71c128400c])))) (.fork (.fork (.fork
    (.tip ([0x192e68a9c229c72112bc00c])) (.tip ([0x192e68aaf229c71c128400c]))) (.tip
    ([0x192e68a9c228472f129c00c]))) (.fork (.tip ([0x192e68aa122bc71c129c00c])) (.tip
    ([0x192e68aaf229c71c128400c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x192e68aa722bc71c128400c])) (.tip ([0x192e68a9c22bc721129c00c]))) (.tip
    ([0x192e68aaf229c721127000c]))) (.fork (.fork (.tip ([0x192e68a9c22bc721129c00c])) (.tip
    ([0x192e68aa122bc71c129c00c]))) (.tip ([0x192e68a9c22bc721129c00c])))) (.fork (.fork (.fork
    (.tip ([0x192e68aaf229c721127000c])) (.tip ([0x192e68a9c229c72f128400c]))) (.tip
    ([0x192e68aaf2270721129c00c]))) (.fork (.tip ([0x192e68aa122bc71c129c00c])) (.tip
    ([0x192e68a9c22bc727128400c]))))))) i)

/-- The stage with 12 crossings scanned. -/
noncomputable def stage12 : Stage :=
  readStage 12 178 1 [20, 22, 19, 3, 18, 5, 16, 12, 15, 10, 13, 6, 11, 4, 8, 1,
  2, 7] [(1, 7), (2, 6), (7, 5), (4, 8), (8, 0), (6, 10), (11, 3), (10, 12), (13, 5), (12, 14), (15,
  3), (5, 17), (16, 14), (3, 19), (18, 14), (19, 21), (20, 22), (22, 14)] (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [] 0 128
  [0x20812200101010404102547020201500820488e04040060104089000808006020812e381010004005])) (.tip
  (readGen [0xe2a54b971244008] 6 134
  [0x3f024448202052808204b8e04040850104097120808104020811c0010100a0004]))) (.tip (readGen
  [0x5c8911c38a95122400a] 7 135 [0x1f811c0010102c4001]))) (.fork (.fork (.tip (readGen
  [0x4470e2e5ca95122400a] 5 133
  [0xf601f812224101016004102548820201f808204709040403d00fc09512080804c020812e541010084007,
  0x8204700040408100fc0890008080])) (.tip (readGen [0x9224470e2a54008] 6 134
  [0x820470004040a8010409722080814201f81222410101f0003]))) (.tip (readGen [0x5ca951c24006] 7
  135 [])))) (.fork (.fork (.fork (.tip (readGen [0x172a548911c24008] 4 132
  [0x3a020811c0010101a8041025ca8202019008204a910404031010409112080804001f811c24101006c006,
  0xfc0910008081])) (.tip (readGen [0x4470e2a54006] 3 131
  [0x16020812a0010101dc03f023800202036807e048800404049010409700080808c01f811200101007c00a,
  0x10409112080813801f812a44101024c03f025ca8202048807e04700040408e010408e0008081]))) (.tip
  (readGen [0x152e5c7092244008] 4 132
  [0x3f025c7020204d008204889040406e00fc0911c08080d0020811c00101014c004]))) (.fork (.fork (.tip
  (readGen [0x111c24004] 4 132
  [0x44020812a00101027803f02544820201f008204a91040403201040972208080620208122241010094006,
  0xfc08e0008081])) (.tip (readGen [0x544891c38b97224400a] 7 135 [0x20812e5410102c4001])))
  (.tip (readGen [0x151c44004] 6 134
  [0x8204b9104040ae010409112080815001f811c241010208003]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x54b972244706] 3 131
  [0x20811c00101019003f025c88202024808204880040404600fc08900080801c01f812e38101002c005])) (.tip
  (readGen [0x17124470e2a54008] 8 136 []))) (.tip (readGen [0x172244704] 4 132
  [0x1f812a00101025004102440020203c008204700040407200fc0972a080809402081120010100c4005]))) (.fork
  (.fork (.tip (readGen [0x4470e2a54b97122400a] 7 135 [0x20812e001010220001])) (.tip
  (readGen [0x547092244006] 7 135 [0x1f812e4410102ac001]))) (.tip (readGen
  [0x2470e2a54b97224400a] 5 133
  [0x1f812e441010290041025c7020204d807e04889040408000fc08e1208080e801f811c00101015c005])))) (.fork
  (.fork (.fork (.tip (readGen [0xe2e5c8911224008] 4 132
  [0xe401f811c24101015404102547020201d007e04709040403100fc09522080803601f812e541010068006,
  0xfc0890008080])) (.tip (readGen [0x92a5470e2244008] 4 132
  [0x4401f811c00101027804102548820204d008204b910404099010409112080810601f812a001010170008,
  0x3f025448202056008204a9104040a601040951c08081]))) (.tip (readGen [0x172a548911c24008] 6 134
  [0xfc0911c08080c001f81222410100a4002]))) (.fork (.tip (readGen [0x547111224006] 5 133
  [0x1f81120010101d803f022400202038007e04b91040403c00fc09712080804801f811c241010084005])) (.tip
  (readGen [0x4470e2e5c006] 5 133
  [0x7e04a80040407b01040972a08080f201f8112001010098003])))))) (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [0x171c24004] 2 130
  [0x20812200101013c041025470202017008204889040401501040911c080801a01f812e541010014005])) (.tip
  (readGen [0x151c38b971244008] 6 134
  [0x820488904040aa00fc08e00080810e01f812e541010214003]))) (.tip (readGen [0x111c38004] 2 130
  [0xd601f81222410101440410254702020258082048800404047010409700080808a0208112001010070007,
  0x7e04a800404090010408e0008080]))) (.fork (.fork (.tip (readGen [0x151c44b971224008] 6 134
  [0x8204b80040408501040911208080be020812e3810100a0003])) (.tip (readGen
  [0x91c38a952244008] 6 134 [0x820488e04040a8010409722080814a01f8122241010208003]))) (.tip
  (readGen [0xe2a54b972244008] 4 132
  [0x1e020812e4410101cc03f024470202037008204709040406800fc08e00080809401f8112001010068006,
  0xfc0971c08081])))) (.fork (.fork (.fork (.tip (readGen [0x111224004] 2 130
  [0x1f81120010101ac04102547020201b007e04709040401c01040911c080802e020812e381010054005])) (.tip
  (readGen [0x5c8911c54006] 5 133
  [0x1f811c0010102b404102544820204f808204b95040409500fc0952208080f601f81120010100fc005]))) (.tip
  (readGen [0x111c24004] 4 132
  [0x1f812a00101027803f02547020202e008204a91040405601040972208080aa01f8122241010094005]))) (.fork
  (.tip (readGen [0x152244704] 2 130
  [0xc601f812a44101011c041025ca820201a807e0488e040402c010408900080801e01f812e441010020007,
  0x8204880040409000fc08e0008080])) (.tip (readGen [0xe2a54b972244008] 6 134
  [0xfc0971c080815c020811c241010294002]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0x111c24004] 2 130
  [0xa2020812224101007003f02384820200b808204a8e0404011010409522080801e020812e441010034007,
  0x8204700040406600fc0910008080])) (.tip (readGen [0x5470e2244006] 3 131
  [0x30020811c00101024c03f025488202047007e04b91040408d00fc0951c08080e201f81120010100e4006,
  0x1040951208081]))) (.tip (readGen [0x112a5470e2e5c008] 4 132
  [0x20812a3810101e004102540020203a807e04889040405a00fc0972a080809a020811200101008c005]))) (.fork
  (.fork (.tip (readGen [0x54702] 3 131
  [0x4102440020204580820488e040404900fc08900080805e020812e44101002c004])) (.tip (readGen
  [0x5470e2244006] 5 133 [0x41023848202057807e04b9104040ad010409512080815201f812a4410101c0004])))
  (.tip (readGen [0x171c44004] 4 132
  [0xfc01f811c0010101e003f02547020203a807e0488e040407200fc0951c08080de01f812e5410101b8006,
  0xfc08e1208080])))) (.fork (.fork (.fork (.tip (readGen [0x4470e1224006] 3 131
  [0xee01f812224101015003f024448202018007e04a8e040402200fc09512080803e01f812e241010074007,
  0x8204700040407d01040890008080])) (.tip (readGen [0x9224470e2a54008] 4 132
  [0x4c020812a441010278041025ca820204e807e04889040407a00fc0910008080ac020812e00101014c006,
  0x10408e0008081]))) (.tip (readGen [0x44a951c24006] 5 133
  [0x7e04a8004040a900fc0952208080bc01f812e441010174003]))) (.fork (.tip (readGen
  [0x151c5c8911224008] 6 134 [0x7e0448004040ae00fc0971208080be01f811c241010100003])) (.tip
  (readGen [0x4470e2a54006] 7 135 [0x1f812e241010220001]))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readGen [0x152e5c704] 2 130
  [0x41024400202021808204b8e040402c01040911c08080100208112001010014004])) (.tip (readGen
  [0x38a951244006] 7 135 [0x20812e4410102c4001]))) (.tip (readGen [0x171c44004] 2 130
  [0x1401f812238101018803f024448202027807e04700040404500fc0972a080808601f8112001010054006,
  0xfc0951c08081]))) (.fork (.fork (.tip (readGen [0x112a5470e1224008] 4 132
  [0x6020812224101017003f02544820201d808204a89040403801040951c080804a020812e24101008c006,
  0x1040950008081])) (.tip (readGen [0x2470e2244006] 5 133
  [0x41025448202057808204a8e04040a900fc09522080814801f812e44101028c004]))) (.tip (readGen
  [0x38b972244006] 3 131
  [0xd8020811c24101019c041025488202032808204b95040406400fc08e00080809001f8112001010060007,
  0x7e04a8e040408d00fc0911c08080])))) (.fork (.fork (.fork (.tip (readGen [0x172244a951c24008]
  4 132 [0x3201f812200101016804102544820201d007e04a8e0404031010409112080804601f812e54101004c006,
  0xfc0950008081])) (.tip (readGen [0x4470e2a54006] 5 133
  [0x20812224101028003f025c8820204a808204b80040407900fc08e0008080e001f8112001010084005]))) (.tip
  (readGen [0x9224470e2e5c008] 4 132
  [0x1f812a00101027404102444820203c007e04a8e040405a00fc0910008080aa01f812e54101014c005]))) (.fork
  (.tip (readGen [0x548911c24006] 5 133
  [0x3f02380020205200820488004040a000fc09722080806601f8122241010084004])) (.tip (readGen
  [0x38b972244006] 5 133 [0x7e04a8e04040ad010408e120808146020812e5410101d0003]))))) (.fork (.fork
  (.fork (.fork (.tip (readGen [0x5c8912a54706] 3 131
  [0x1f812a001010234041024400202026007e04a8e040404800fc089000808024020812e54101002c005])) (.tip
  (readGen [0x5ca951c44006] 3 131
  [0x22020812a441010234041025ca8202045807e0488e040406500fc09500080809801f81120010100dc007,
  0x82048890404097010408e0008081]))) (.tip (readGen [0x54b972244706] 5 133
  [0x3f025c0020204a8082048800404079010408e0008080e802081120010100cc004]))) (.fork (.fork (.tip
  (readGen [0x54702] 1 129
  [0x1201f81223810100d003f022400202016807e04b95040402b010409522080801201f812e381010008006,
  0x1040910008081])) (.tip (readGen [0x24a951c38b97224400a] 7 135 [0x20812e5410102ac001])))
  (.tip (readGen [0x2470e2e5ca95224400a] 5 133
  [0x20812238101029c041025ca8202052008204a9104040a300fc09112080810201f811c001010160005])))) (.fork
  (.fork (.fork (.tip (readGen [0x38a952e5c891122400a] 5 133
  [0x3f02240020203a007e04709040405701040971c080807801f811c2410100cc004])) (.tip (readGen
  [0x547092244006] 5 133
  [0x4801f811c00101028003f025c8820204d807e04889040407600fc0911208080e001f812e00101016c006,
  0x1040911c08081]))) (.tip (readGen [0x248912a5470e2e5c00a] 5 133
  [0x7e04a8004040a701040910008080ba020812e54101016c003]))) (.fork (.tip (readGen
  [0x5470e2e5c891122400a] 5 133
  [0x1f81120010102b403f02544820202e807e04709040403f010409522080807a020812e5410100f0005])) (.tip
  (readGen [0x4470e2a54006] 5 133
  [0x3f025448202043007e04b95040407b01040970008080f2020811200101009c004])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readGen [0x44702] 1 129
  [0xc2020812200101011004102548820201a007e04480040400c00fc0951c080801201f812e44101001c006,
  0x10408e0008080])) (.tip (readGen [0x111c384892a54008] 6 134
  [0x10409712080810e020812a2410101f0002]))) (.tip (readGen [0x111c38a952e5c008] 4 132
  [0x24020811c0010101b803f024448202029808204b8e040404d01040910008080940208112001010078006,
  0xfc0970008081]))) (.fork (.fork (.tip (readGen [0x111c38b971224008] 6 134
  [0x8204a80040408700fc09512080805201f812e5410100a0003])) (.tip (readGen [0x547092244006] 5
  133 [0x3f025488202054807e04b9504040a700fc0910008080bc020812e00101016c004]))) (.tip
  (readGen [0x2470e2244006] 3 131
  [0x3001f81222410101f403f023848202038807e04a91040406900fc0972208080ce01f811c001010150006,
  0x1040951c08081])))) (.fork (.fork (.fork (.tip (readGen [0x152e5c7111224008] 4 132
  [0x3f022400202037008204b8e040403800fc08e12080803c0208122381010068004])) (.tip (readGen
  [0x547092244006] 3 131
  [0x3001f812e54101025c03f02444820203680820488e040406900fc0950008080b2020812e381010140007,
  0x7e04700040409c00fc0952208081]))) (.tip (readGen [0x548911c24006] 5 133
  [0x1f812200101028003f02447020202f007e04b95040405800fc0972208080ae01f812224101009c005]))) (.fork
  (.tip (readGen [0x547111224006] 3 131
  [0x7201f812e5410100dc03f025448202011007e04709040401f01040911c080803201f812e381010058007,
  0x7e04480040406d00fc0952208080])) (.tip (readGen [0x151c44004] 6 134
  [0x7e0488904040a800fc09712080810a020811c0010101f0003]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x152e5c8911c24008] 4 132
  [0xd001f812200101014c03f025c88202019008204889040401e00fc08e120808034020812e38101004c006,
  0x10408e0008080])) (.tip (readGen [0x151c44004] 4 132
  [0x1e020812a24101020c03f02380020203d007e04b95040407500fc0911c08080e601f81120010100ec009,
  0x20812224101029804102444820204d008204700040409201040972208081]))) (.tip (readGen
  [0x92244004] 2 130
  [0x1f812a381010258041024448202035807e0488e0404066010408e0008080a2020812e38101013c005]))) (.fork
  (.fork (.tip (readGen [0x5ca951c24006] 3 131
  [0x20812200101025c03f02444820201b808204b95040402f00fc09522080802401f8122381010040005])) (.tip
  (readGen [0x547172244006] 7 135 [0x10408e120808162020812e2410102ac002]))) (.tip
  (readGen [0x54b971c44006] 5 133
  [0x1f811c24101020003f02380020203c807e04b8e040407600fc0911c08080e801f812e3810101c0005])))) (.fork
  (.fork (.fork (.tip (readGen [0x4470e2a54b97122400a] 5 133
  [0x2081120010101e403f02444820202b807e04889040403300fc0971c080804801f812e241010084006,
  0x10408e0008081])) (.tip (readGen [0x447092a54006] 5 133
  [0x41023800202054807e04a9104040a000fc09722080813e01f8122241010218004]))) (.tip (readGen
  [0x151c24004] 6 134 [0x7e0488004040a801040972a08080c0020812e44101017c003]))) (.fork (.tip
  (readGen [0x447151224006] 5 133
  [0x3f023800202057807e04b91040403f00fc09522080804e01f812a441010084004])) (.tip (readGen
  [0x38b971244006] 5 133
  [0x1f812224101028c041025470202042008204a89040408101040972a0808100020811c001010098005]))))))))
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x5c702] 1 129
  [0x20812200101010804102547020201580820488e04040070104089000808008020812e541010008005])) (.tip
  (readGen [0xe2e5ca951244008] 6 134
  [0x8204a9104040b000fc0972a0808104020811c0010100a4003]))) (.tip (readGen [0x44002] 1 129
  [0x1201f812238101018403f024448202027007e04700040404400fc0971c080808401f8112001010050006,
  0xfc0951c08081]))) (.fork (.fork (.tip (readGen [0x111c38a951224008] 6 134
  [0x41023800202041007e04480040407c010409722080808001f812e2410100a0004])) (.tip (readGen
  [0x24b97224470e2a5400a] 7 135 [0x10408e00080815601f8122241010220002]))) (.tip (readGen
  [0xe2244004] 2 130
  [0xd6020811c241010198041025488202031808204b91040406200fc08e00080808e01f811200101005c007,
  0x7e04a8e040408c00fc0911c08080])))) (.fork (.fork (.fork (.tip (readGen [0x44a951c24006] 3
  131 [0xb2020812a2410100e403f025470202018008204a91040402f010409112080804401f812e441010048007,
  0x7e04a80040409800fc0910008080])) (.tip (readGen [0x111c38b972a54008] 4 132
  [0x3a01f812a44101025003f025ca8202049008204a80040407800fc08e0008080de01f8112001010080006,
  0x1040911208081]))) (.tip (readGen [0x248911c38006] 3 131
  [0x1f812a00101027004102444820203b807e04a8e040405900fc0910008080a801f812e001010148005]))) (.fork
  (.fork (.tip (readGen [0x5c8911c24006] 5 133
  [0x1f811c00101028c04102540020204f807e04a89040403f01040972a08080660208122241010098005])) (.tip
  (readGen [0xe2a544972244008] 8 136 []))) (.tip (readGen [0xe2244004] 4 132
  [0x3f02547020205600820470904040a201040952208080e6020812e4410101c8004]))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0x112a54704] 2 130
  [0x18020812200101012c03f025470202023807e04a91040402c00fc089000808022020812e441010028006,
  0xfc0950008081])) (.tip (readGen [0x151c44004] 2 130
  [0x18020812e54101022803f024470202031807e04a80040404b01040971c080808601f81120010100d8008,
  0x4102444820204b008204700040409001040952208081]))) (.tip (readGen [0x152244704] 4 132
  [0x3f0244002020490082047000404073010409722080809402081120010100c8004]))) (.fork (.fork (.tip
  (readGen [0x4470e2e5ca95122400a] 7 135 [])) (.tip (readGen [0x92a5470e2244008] 6
  134 [0x104097220808154020812a4410102a0002]))) (.tip (readGen [0x91c38a952244008] 4 132
  [0x3401f81222410101fc03f023848202039808204b95040406a01040972208080d001f811c001010158008,
  0x41024470202053008204a9104040a201040911c08081])))) (.fork (.fork (.fork (.tip (readGen
  [0xe2a548911224008] 4 132
  [0xe601f811c24101015804102447020201d807e04709040403201040972a0808036020812e441010068006,
  0xfc0890008080])) (.tip (readGen [0x24a951c38b97224400a] 5 133
  [0x4e020812a38101028c03f02380020204f808204b95040409b010409112080810801f812a001010174007,
  0x7e04a8904040ad01040952208081]))) (.tip (readGen [0x92244a951c38008] 4 132
  [0x7e04a8004040a601040910008080b8020812e001010168003]))) (.fork (.tip (readGen
  [0x151c388911224008] 4 132
  [0x1f81120010102b003f02544820202e007e04709040403e0104095220808076020812e4410100e8005])) (.tip
  (readGen [0x111c38a952e5c008] 6 134 [0xfc0970008080f801f81120010100a0002])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0x54b971c24006] 3 131
  [0x41024400202028008204b8e040402f010409112080802c0208122381010038004])) (.tip (readGen
  [0x547171244006] 7 135 [0x10409112080815601f811c001010220002]))) (.tip (readGen
  [0x4470e2e5c006] 3 131
  [0xd801f8122241010148041025470202026008204880040404801040972a080808c0208112001010074007,
  0x7e04a800404091010408e0008080]))) (.fork (.fork (.tip (readGen [0x4470e1224006] 5 133
  [0x8204a80040408600fc09512080804e01f812e241010098003])) (.tip (readGen
  [0x2470e2a54b97224400a] 7 135 [0x104097120808162020812e3810102ac002]))) (.tip (readGen
  [0xe2e5ca952244008] 4 132
  [0x1f812e5410101cc03f025488202039007e0488e040406f010408e1208080d401f811200101006c005])))) (.fork
  (.fork (.fork (.tip (readGen [0x5c7111224006] 3 131
  [0x1f81120010101b004102547020201b807e04709040401d01040911c0808030020812e541010058005])) (.tip
  (readGen [0x17224470e2a54008] 6 134
  [0x3f023800202057008204b8904040a100fc0972208080f801f8112001010100004]))) (.tip (readGen
  [0x5c8911c24006] 5 133
  [0x1f812a00101027c03f02547020202e808204a91040405801040972a08080ae01f8122241010098005]))) (.fork
  (.tip (readGen [0x5ca952244706] 3 131
  [0x20812200101024403f023800202032807e04b95040404900fc0952208080900208112001010040005])) (.tip
  (readGen [0x5ca951c44006] 5 133
  [0x1f812224101029c03f025448202042008204700040407b01040972a08080ec02081120010100f4005]))))) (.fork
  (.fork (.fork (.fork (.tip (readGen [0x5c8911c24006] 3 131
  [0xa4020812224101007403f02384820200c008204a8e04040120104095220808020020812e541010038007,
  0x8204700040406700fc0910008080])) (.tip (readGen [0x151c38b972244008] 4 132
  [0x32020811c00101025003f025ca8202047808204a91040407500fc0951c08080e401f81120010100e8006,
  0x1040951208081]))) (.tip (readGen [0x547112e5c006] 5 133
  [0x41025c7020203c808204b80040407600fc0911208080b60208112001010090004]))) (.fork (.fork (.tip
  (readGen [0x151c24004] 2 130
  [0x2c01f81222410100d8041025ca8202017007e04a91040401100fc0911c080801e01f812e381010014006,
  0x1040910008081])) (.tip (readGen [0x151c38b972244008] 6 134
  [0x820470904040b000fc0972a080815c020812a2410102a8003]))) (.tip (readGen [0x151c44004] 4 132
  [0xfe020811c0010101e8041025ca820203a807e0488e040407301040972a08080de020812e3810101b8008,
  0x41025488202056007e04a89040408300fc08e1208080])))) (.fork (.fork (.fork (.tip (readGen
  [0x111c38b971224008] 4 132
  [0xf001f812224101015403f024448202018807e04a8e040402300fc09512080804001f812e541010078007,
  0x8204700040407e01040890008080])) (.tip (readGen [0x248911c38b972a5400a] 5 133
  [0x20811c00101029c041025ca8202050008204a91040409f00fc0911208080f601f8122001010160005]))) (.tip
  (readGen [0x172244a951c24008] 6 134
  [0x7e04a8004040aa00fc0952208080c001f812e54101017c003]))) (.fork (.tip (readGen
  [0x172a547111224008] 6 134 [0xfc0911208080c001f811c2410100a4002])) (.tip (readGen
  [0xe1244004] 4 132
  [0x1f8122241010288041025470202041808204a89040407f01040971208080fc020811c001010094005])))))))
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x24002] 1 129
  [0x208122001010138041025470202016808204889040401401040911c080801801f812e381010010005])) (.tip
  (readGen [0x5470e1244006] 5 133
  [0x41024448202054807e04700040408600fc097120808108020812a2410101d8004]))) (.tip (readGen
  [0x54b971c44006] 3 131
  [0x1f812e38101022c03f024470202032007e04889040405000fc08e00080808c01f8112001010058005]))) (.fork
  (.fork (.tip (readGen [0x44a951c38b97122400a] 5 133
  [0x20812a00101021004102444820202e807e04a89040403d01040951c080804c020812e541010090005])) (.tip
  (readGen [0x91c38b972244008] 6 134
  [0x8204a8904040b001040951c080815401f812e541010294003]))) (.tip (readGen [0x38a952244006] 3
  131 [0xda020811c2410101a403f025ca8202032807e04b91040406400fc08e00080809201f8112001010064008,
  0x3f024470202047007e04a91040407100fc0911c08080])))) (.fork (.fork (.fork (.tip (readGen
  [0x5c8951c24006] 5 133
  [0x1f812e00101026c03f02440020202d808204b89040403c00fc0971c08080660208122241010090005])) (.tip
  (readGen [0x111c54004] 4 132
  [0x58020812a241010278041025c8820204a008204a91040409200fc0952208080f401f81120010100f8006,
  0xfc08e0008081]))) (.tip (readGen [0x248911c38a952e5c00a] 5 133
  [0x3f025c00202050008204889040407900fc0971c08080b601f812200101015c004]))) (.fork (.tip
  (readGen [0x152e5c8911c24008] 6 134
  [0x3f023800202052808204b8004040a100fc09712080808002081222410100a0004])) (.tip (readGen
  [0x38a952244006] 5 133 [0x820470904040a400fc0972208080e801f81223810101c0003]))))) (.fork (.fork
  (.fork (.fork (.tip (readGen [0x172254704] 4 132
  [0x3f025c00202047808204880040404d00fc0971c080809401f811200101004c004])) (.tip (readGen
  [0x151c44004] 4 132
  [0x34020811c001010248041025c88202047807e0488e040407300fc09700080809a01f81120010100e0006,
  0x1040911208081]))) (.tip (readGen [0x44a951c38006] 3 131
  [0x1c020812a00101022c04102547020203b807e04889040405900fc0970008080980208112001010088006,
  0xfc0950008081]))) (.fork (.fork (.tip (readGen [0x172a54704] 2 130
  [0x20812200101022803f02447020201a807e04480040402e00fc0972a0808058020812a441010028005])) (.tip
  (readGen [0x151c24b972244008] 8 136 []))) (.tip (readGen [0x44002] 3 131
  [0x1f811c2410101f403f02380020203b807e0488e040407100fc0951c08080da01f812e3810101b0005])))) (.fork
  (.fork (.fork (.tip (readGen [0x38b972a54891122400a] 5 133
  [0xfc08e1208080b002081223810100f4002])) (.tip (readGen [0x151c24b972244008] 6 134
  [0x5c020812e4410102a0041025c70202052807e0470004040a1010409112080810a01f812e00101017c006,
  0xfc0971208081]))) (.tip (readGen [0x151c248912e5c008] 6 134
  [0xfc097000808150020812200101017c002]))) (.fork (.tip (readGen [0x547111224006] 5 133
  [0xe001f812224101017803f025ca820201e807e04b91040403c00fc08e12080804e01f811c241010084006,
  0xfc0890008080])) (.tip (readGen [0x111c38b972a54008] 6 134
  [0x7e04a89040408700fc0972a08080f802081120010100a4003])))))) (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [0x172244704] 2 130
  [0xc4020812200101011404102548820201a807e04480040400d00fc0951c080801401f812e541010020006,
  0x10408e0008080])) (.tip (readGen [0x4470e2e5c4892a5400a] 7 135 [0x20812e541010220001])))
  (.tip (readGen [0x44702] 3 131
  [0x2602081220010101dc041023800202038807e04a91040404900fc09722080809002081120010100c0006,
  0xfc0950008081]))) (.fork (.fork (.tip (readGen [0x111c38a951224008] 6 134
  [0x8204480040407c01040972a0808052020812e2410100a0003])) (.tip (readGen [0x172a547092244008]
  6 134 [0x7e04a9104040aa00fc0972a080815001f8122001010180003]))) (.tip (readGen
  [0x91c38b972244008] 4 132
  [0x3201f81222410101f803f023848202039007e04a91040406a00fc0972a08080d001f811c001010154006,
  0x1040951c08081])))) (.fork (.fork (.fork (.tip (readGen [0x388911224006] 3 131
  [0xe201f811c24101015004102547020201c807e04709040403000fc09522080803201f812e441010060006,
  0xfc0890008080])) (.tip (readGen [0x172a547092244008] 4 132
  [0x3401f812a44101026403f02444820203a807e04889040406f01040911c08080d401f812a001010168007,
  0x7e04700040409d00fc0972a08081]))) (.tip (readGen [0x152e5c8911c24008] 6 134
  [0x7e04b8004040a100fc0971c08080be01f81222410100a0003]))) (.fork (.tip (readGen
  [0x172a547111224008] 4 132
  [0xde01f812a4410100e803f025ca820201c007e04a89040402300fc08e120808040020812238101006c007,
  0x7e04480040407500fc0890008080])) (.tip (readGen [0x111c38004] 4 132
  [0x7e04a80040407a01040970008080f001f8112001010094003]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x548911c24006] 3 131
  [0x6001f81223810100bc04102444820200f807e04709040401900fc0972a080802001f812e441010038008,
  0x3f02440020204e008204700040406901040952208080])) (.tip (readGen [0x547172244006] 5 133
  [0x20812e24101026c04102380020204a808204b91040407600fc0971c08080e801f81120010100f0005]))) (.tip
  (readGen [0x5c7092244006] 3 131
  [0x1f812a38101025c041024448202036007e0488e0404067010408e0008080a4020812e541010140005]))) (.fork
  (.fork (.tip (readGen [0x151c24004] 4 132
  [0x4102440020204d007e04889040403801040911c080806401f812e44101004c004])) (.tip (readGen
  [0x15122470e2244008] 6 134 [0x10409722080816001f812a441010208002]))) (.tip (readGen
  [0x5ca951c44006] 5 133
  [0x20812a4410102b4041024448202053807e04709040408101040972a08080e001f81120010100f4005])))) (.fork
  (.fork (.fork (.tip (readGen [0x111c38a951224008] 4 132
  [0x7601f811c2410100e003f024448202019007e04a89040402501040972a0808040020812e24101007800a,
  0x10408e0008080fe01f81120010101e803f02444820202b008204a91040403e010408e1208080])) (.tip
  (readGen [0x1722447092a54008] 6 134
  [0x820470004040aa00fc0972a080814201f812224101021c003]))) (.tip (readGen [0x5c8951c24006] 7
  135 [0x1f812e0010102ac001]))) (.fork (.tip (readGen [0x1722447151224008] 6 134
  [0x7e0470004040b000fc0972a080808001f812a4410100a4003])) (.tip (readGen [0x38a951244006] 5
  133 [0x5e01f812224101029003f025ca8202040807e04b89040408000fc08e1208080ec020811c00101009c006,
  0x1040952208081])))))))))

/-- The kept slots of step 12. -/
noncomputable def step12Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 0 1 [])) (.tip (readKept 226 1 [0x1040800140001]))) (.fork (.tip (readKept 106 1
  [0xfc0800154001])) (.tip (readKept 318 1 [])))) (.fork (.fork (.tip (readKept 69 1
  [0xfc0981208080ac01f8130241010138002])) (.tip (readKept 271 1 []))) (.tip (readKept 170 1 []))))
  (.fork (.fork (.fork (.tip (readKept 39 1 [0x208130541010158001])) (.tip (readKept 246 1
  [0x7e04709040403e00fc08000e8002]))) (.fork (.tip (readKept 139 1 [0x2081305c101006c001])) (.tip
  (readKept 348 1 [0x1040800100001])))) (.fork (.fork (.tip (readKept 86 1 [0x20812a001010054001]))
  (.tip (readKept 290 1 [0x20812e24101015c001]))) (.tip (readKept 196 1 [0x1f812a381010050001])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 12 1 [0x1040800008001])) (.tip (readKept 238 1
  [0x1040800104001]))) (.fork (.tip (readKept 122 1 [0x10408000d4001])) (.tip (readKept 335 1 []))))
  (.fork (.fork (.tip (readKept 78 1 [])) (.tip (readKept 279 1 []))) (.tip (readKept 180 1 []))))
  (.fork (.fork (.fork (.tip (readKept 55 1 [0x2081305c1010128001])) (.tip (readKept 263 1 [])))
  (.fork (.tip (readKept 155 1 [0x1f8130001010134001])) (.tip (readKept 370 1 [])))) (.fork (.fork
  (.tip (readKept 94 1 [])) (.tip (readKept 302 1 []))) (.tip (readKept 208 1
  [0xfc09500080800e01f812e541010014002])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 6 1
  [])) (.tip (readKept 232 1 [0xfc08e00080809c01f811c2410100e4002]))) (.fork (.tip (readKept 117 1
  [0x1f81305c1010084001])) (.tip (readKept 324 1 [0x10408000c0001])))) (.fork (.fork (.tip (readKept
  73 1 [])) (.tip (readKept 275 1 []))) (.tip (readKept 174 1 [])))) (.fork (.fork (.fork (.tip
  (readKept 49 1 [])) (.tip (readKept 251 1 [0x2081305c1010044001]))) (.fork (.tip (readKept 151 1
  [0x20813038101013c001])) (.tip (readKept 356 1 [])))) (.fork (.fork (.tip (readKept 90 1
  [0x20812e001010028001])) (.tip (readKept 296 1 [0x20812e241010054001]))) (.tip (readKept 201 1
  []))))) (.fork (.fork (.fork (.fork (.tip (readKept 28 1 [0xfc080002c001])) (.tip (readKept 242 1
  [0x8204000a001f811c2410100e0002]))) (.fork (.tip (readKept 131 1 [0xfc080012c001])) (.tip
  (readKept 342 1 [])))) (.fork (.fork (.tip (readKept 82 1 [0x7e04b80040405300fc0800078002])) (.tip
  (readKept 285 1 [0x1f8130241010040001]))) (.tip (readKept 186 1 [0x10408000dc001])))) (.fork
  (.fork (.fork (.tip (readKept 65 1 [])) (.tip (readKept 267 1 []))) (.fork (.tip (readKept 159 1
  [0x2081305c1010134001])) (.tip (readKept 375 1 [0x2081305c1010000001])))) (.fork (.fork (.tip
  (readKept 100 1 [])) (.tip (readKept 307 1 [0x2081305c1010148001]))) (.tip (readKept 216 1
  [0x104080003c001]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 3 1
  [0x1f8130381010060001])) (.tip (readKept 228 1 [0xfc0800074001]))) (.fork (.tip (readKept 112 1
  [0x2081305c1010110001])) (.tip (readKept 321 1 [0x1f81305410100fc001])))) (.fork (.fork (.tip
  (readKept 71 1 [0x10409812080808802081302410100b8002])) (.tip (readKept 273 1 []))) (.tip
  (readKept 172 1 [])))) (.fork (.fork (.fork (.tip (readKept 41 1 [0x2081305c1010124001])) (.tip
  (readKept 248 1 [0x1040800108001]))) (.fork (.tip (readKept 147 1 [])) (.tip (readKept 351 1
  [])))) (.fork (.fork (.tip (readKept 88 1 [])) (.tip (readKept 293 1 [0x20813024101001c001])))
  (.tip (readKept 198 1 []))))) (.fork (.fork (.fork (.fork (.tip (readKept 20 1 [0xfc0800030001]))
  (.tip (readKept 240 1 []))) (.fork (.tip (readKept 125 1 [0x2081305c10100b4001])) (.tip (readKept
  337 1 [])))) (.fork (.fork (.tip (readKept 80 1 [0x7e04a80040405700fc08000a0002])) (.tip (readKept
  282 1 [0x1f812e2410100f8001]))) (.tip (readKept 183 1 [0x1f8130001010138001])))) (.fork (.fork
  (.fork (.tip (readKept 60 1 [0x2081305c10100cc001])) (.tip (readKept 265 1 []))) (.fork (.tip
  (readKept 157 1 [0x2081300010100d8001])) (.tip (readKept 372 1
  [0x82040004001f812a001010050002])))) (.fork (.fork (.tip (readKept 97 1 [0x208130541010088001]))
  (.tip (readKept 304 1 [0x10408000bc001]))) (.tip (readKept 210 1 [0x2081305c1010014001]))))))
  (.fork (.fork (.fork (.fork (.fork (.tip (readKept 9 1 [0x20813038101010c001])) (.tip (readKept
  236 1 [0x104080009c001]))) (.fork (.tip (readKept 120 1 [])) (.tip (readKept 332 1 [])))) (.fork
  (.fork (.tip (readKept 75 1 [0x1f813054101006c001])) (.tip (readKept 277 1 []))) (.tip (readKept
  177 1 [])))) (.fork (.fork (.fork (.tip (readKept 53 1 [0x2081303810100cc001])) (.tip (readKept
  258 1 [0x2081305c101005c001]))) (.fork (.tip (readKept 153 1 [])) (.tip (readKept 361 1
  [0x2081305c10100c4001])))) (.fork (.fork (.tip (readKept 92 1 [])) (.tip (readKept 299 1 [])))
  (.tip (readKept 204 1 [0x10408000a0001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 36 1
  [0x1040800048001])) (.tip (readKept 244 1 []))) (.fork (.tip (readKept 136 1
  [0x1f812a241010050001])) (.tip (readKept 346 1 [])))) (.fork (.fork (.tip (readKept 84 1 []))
  (.tip (readKept 287 1 [0x208130541010010001]))) (.tip (readKept 191 1 [0xfc08000f4001])))) (.fork
  (.fork (.fork (.tip (readKept 67 1 [])) (.tip (readKept 269 1 []))) (.fork (.tip (readKept 168 1
  [])) (.tip (readKept 385 1 [0x2081305c10100c8001])))) (.fork (.fork (.tip (readKept 103 1
  [0x208130541010124001])) (.tip (readKept 313 1 [0xfc0800118001]))) (.tip (readKept 221 1
  [0xfc0800070001])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 1 1 []))
  (.tip (readKept 227 1 [0x1f81305410100e4001]))) (.fork (.tip (readKept 107 1
  [0x2081305c1010158001])) (.tip (readKept 319 1 [])))) (.fork (.fork (.tip (readKept 70 1
  [0x20811c0010100f803f020003d00fc08000f0003])) (.tip (readKept 272 1 []))) (.tip (readKept 171 1
  [])))) (.fork (.fork (.fork (.tip (readKept 40 1 [0xfc0800068001])) (.tip (readKept 247 1
  [0x20813038101005c001]))) (.fork (.tip (readKept 146 1 [])) (.tip (readKept 349 1 [])))) (.fork
  (.fork (.tip (readKept 87 1 [])) (.tip (readKept 291 1 []))) (.tip (readKept 197 1 []))))) (.fork
  (.fork (.fork (.fork (.tip (readKept 13 1 [0x2081305c1010060001])) (.tip (readKept 239 1
  [0x1f81305410100c4001]))) (.fork (.tip (readKept 123 1 [0x1f8130541010130001])) (.tip (readKept
  336 1 [0x1040800150001])))) (.fork (.fork (.tip (readKept 79 1 [])) (.tip (readKept 281 1
  [0x2081302410100c4001]))) (.tip (readKept 181 1 [])))) (.fork (.fork (.fork (.tip (readKept 59 1
  [0xfc080008c001])) (.tip (readKept 264 1 [0x20812e24101014c001]))) (.fork (.tip (readKept 156 1
  [0xfc0800098001])) (.tip (readKept 371 1 [])))) (.fork (.fork (.tip (readKept 95 1 [])) (.tip
  (readKept 303 1 []))) (.tip (readKept 209 1 [0x7e040003c020812e541010050002])))))) (.fork (.fork
  (.fork (.fork (.fork (.tip (readKept 7 1 [])) (.tip (readKept 235 1
  [0x10408e00080805c020811c24101005c002]))) (.fork (.tip (readKept 119 1 [0x208130541010134001]))
  (.tip (readKept 325 1 [0x2081305c10100fc001])))) (.fork (.fork (.tip (readKept 74 1
  [0x1040800094001])) (.tip (readKept 276 1 [0x1f812e241010028001]))) (.tip (readKept 175 1 []))))
  (.fork (.fork (.fork (.tip (readKept 51 1 [0x1f8130381010128001])) (.tip (readKept 253 1
  [0x2081305c10100e4001]))) (.fork (.tip (readKept 152 1 [])) (.tip (readKept 359 1
  [0x1f811c001010000001])))) (.fork (.fork (.tip (readKept 91 1 [])) (.tip (readKept 297 1 [])))
  (.tip (readKept 203 1 [0x208130001010014001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 29 1
  [0x2081305c101010c001])) (.tip (readKept 243 1 [0x1f81303810100e4001]))) (.fork (.tip (readKept
  132 1 [0x2081305c10100b4001])) (.tip (readKept 345 1
  [0x7e04b89040401101040971c080802001f812e001010014003])))) (.fork (.fork (.tip (readKept 83 1
  [0x208130241010014001])) (.tip (readKept 286 1 [0xfc0800038001]))) (.tip (readKept 187 1
  [0x2081305c1010138001])))) (.fork (.fork (.fork (.tip (readKept 66 1 [])) (.tip (readKept 268 1
  []))) (.fork (.tip (readKept 164 1 [0x2081305c10100d8001])) (.tip (readKept 377 1
  [0x2081305c101001c001])))) (.fork (.fork (.tip (readKept 101 1 [])) (.tip (readKept 309 1
  [0x2081305c1010144001]))) (.tip (readKept 217 1 [0x2081305c1010114001]))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.tip (readKept 5 1 [0x208130381010084001])) (.tip (readKept 229 1 [])))
  (.fork (.tip (readKept 116 1 [0x1040800020001])) (.tip (readKept 323 1 [0x2081305c10100a8001]))))
  (.fork (.fork (.tip (readKept 72 1 [])) (.tip (readKept 274 1 [0x1f812a241010054001]))) (.tip
  (readKept 173 1 [])))) (.fork (.fork (.fork (.tip (readKept 48 1 [])) (.tip (readKept 249 1
  [0x1f81305410100c8001]))) (.fork (.tip (readKept 149 1 [0x1f8130381010114001])) (.tip (readKept
  354 1 [0x20811c00101001c001])))) (.fork (.fork (.tip (readKept 89 1 [])) (.tip (readKept 295 1
  [0x1f8130241010000001]))) (.tip (readKept 199 1 []))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 21 1 [0x2081305c1010088001])) (.tip (readKept 241 1 []))) (.fork (.tip (readKept 127 1
  [0x2081305c1010130001])) (.tip (readKept 340 1 [0x10409512080806401f812a3810100c4002])))) (.fork
  (.fork (.tip (readKept 81 1 [])) (.tip (readKept 283 1 []))) (.tip (readKept 185 1
  [0x2081300010100b8001])))) (.fork (.fork (.fork (.tip (readKept 64 1 [])) (.tip (readKept 266 1
  []))) (.fork (.tip (readKept 158 1 [0xfc08000d0001])) (.tip (readKept 373 1
  [0x1f813054101001c001])))) (.fork (.fork (.tip (readKept 99 1 [0x1f81305c1010058001])) (.tip
  (readKept 305 1 [0x1f8130541010144001]))) (.tip (readKept 215 1 [])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readKept 11 1 [0x1f8130381010120001])) (.tip (readKept 237 1 []))) (.fork
  (.tip (readKept 121 1 [])) (.tip (readKept 333 1 [])))) (.fork (.fork (.tip (readKept 77 1
  [0x2081305c101000c001])) (.tip (readKept 278 1 [0x20812e2410100e0001]))) (.tip (readKept 179 1
  [])))) (.fork (.fork (.fork (.tip (readKept 54 1 [0x1040800064001])) (.tip (readKept 262 1
  [0x20812a24101015c001]))) (.fork (.tip (readKept 154 1 [0x10408000d0001])) (.tip (readKept 366 1
  [0x2081305c1010040001])))) (.fork (.fork (.tip (readKept 93 1 [])) (.tip (readKept 301 1 [])))
  (.tip (readKept 205 1 []))))) (.fork (.fork (.fork (.fork (.tip (readKept 37 1
  [0x2081305c1010120001])) (.tip (readKept 245 1 []))) (.fork (.tip (readKept 137 1 [])) (.tip
  (readKept 347 1 [])))) (.fork (.fork (.tip (readKept 85 1 [])) (.tip (readKept 289 1
  [0x1f81305c1010004001]))) (.tip (readKept 192 1 [0x2081305c10100b8001])))) (.fork (.fork (.fork
  (.tip (readKept 68 1 [0x20810002a808204700040403800fc08000dc003])) (.tip (readKept 270 1 [])))
  (.fork (.tip (readKept 169 1 [])) (.tip (readKept 393 1 [0x2081305c1010010001])))) (.fork (.fork
  (.tip (readKept 105 1 [0x1f81305c10100ec001])) (.tip (readKept 314 1 [0x2081305c1010148001])))
  (.tip (readKept 222 1 [0x2081305c101013c001])))))))))

/-- The pivots of step 12. -/
noncomputable def step12Pivots : Store Pivot :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot
  381 383 1 1 [] [])) (.tip (readPivot 350 353 1 (-1) [] [0x1702fc0800580001]))) (.tip (readPivot
  376 379 1 1 [] [0x17030408005e8001]))) (.fork (.fork (.tip (readPivot 367 369 1 (-1) []
  [0x10409712080831a020812e3810105f4002])) (.tip (readPivot 252 255 1 1 [] [0x17030408003f8001])))
  (.tip (readPivot 320 327 1 (-1) [] [0x1502fc0800518001])))) (.fork (.fork (.fork (.tip (readPivot
  4 18 1 1 [] [0xe03040800044001])) (.tip (readPivot 33 35 1 1 []
  [0x820470004040e900fc08e12080807a020812e3810100b4003]))) (.tip (readPivot 200 207 1 1 []
  [0x3040800338001]))) (.fork (.tip (readPivot 14 16 1 1 []
  [0x4102380020206d007e04480040401e00fc0951c080802c01f812e541010044004])) (.tip (readPivot 230 280 1
  (-1) [] [0xfc0972a08081d201f811c0010102f0002]))))) (.fork (.fork (.fork (.fork (.tip (readPivot
  394 396 1 (-1) [] [])) (.tip (readPivot 113 115 1 1 []
  [0x7e04700040416f01040970008082ca01f812e24101023c003]))) (.tip (readPivot 76 144 1 1 []
  [0x170304080023c001]))) (.fork (.fork (.tip (readPivot 206 214 1 (-1) [] [])) (.tip (readPivot 334
  339 1 (-1) [] [0x1502fc0800548001]))) (.tip (readPivot 118 161 1 (-1) [] [0x1502fc0800280001]))))
  (.fork (.fork (.fork (.tip (readPivot 96 23 1 1 [] [0x1503040800058001])) (.tip (readPivot 128 130
  1 (-1) [] [0x3f0224002020c1007e04a8904040ce00fc08e120808118020812e541010214004]))) (.tip
  (readPivot 365 368 1 1 [] [0x17030408005bc001]))) (.fork (.tip (readPivot 150 224 1 (-1) []
  [0xe02fc080037c001])) (.tip (readPivot 111 114 1 (-1) [] [0x1702fc08001c4001])))))) (.fork (.fork
  (.fork (.fork (.fork (.tip (readPivot 2 15 1 1 [] [0xe03040800038001])) (.tip (readPivot 384 387 1
  (-1) [] [0x1702fc0800608001]))) (.tip (readPivot 22 24 1 (-1) []
  [0xfc089000808054020812e541010064002]))) (.fork (.fork (.tip (readPivot 10 34 1 1 []
  [0xe03040800084001])) (.tip (readPivot 315 317 1 (-1) []
  [0x41025c482020ab808204700040414900fc0971c080820601f8112001010214004]))) (.tip (readPivot 386 388
  1 1 [] [0x8204709040418a00fc0972a080830a020812a2410105e8003])))) (.fork (.fork (.fork (.tip
  (readPivot 357 300 1 (-1) [] [])) (.tip (readPivot 56 58 1 1 []
  [0x7e0470904040bc01040951c080810001f812e5410100f4003]))) (.tip (readPivot 329 331 1 1 []
  [0xfc08e00080830a01f811200101023c002]))) (.fork (.tip (readPivot 102 43 1 (-1) []
  [0x1502fc08000a8001])) (.tip (readPivot 257 260 1 (-1) [] [0x1702fc080040c001]))))) (.fork (.fork
  (.fork (.fork (.tip (readPivot 288 398 1 1 [] [0x1703040800634001])) (.tip (readPivot 306 316 1 1
  [] [0x17030408004ec001]))) (.tip (readPivot 163 166 1 1 [] [0x1703040800294001]))) (.fork (.fork
  (.tip (readPivot 25 27 1 1 [] [0x1f81120010100b4001])) (.tip (readPivot 108 110 1 (-1) []
  [0x3f0238002020b5008204a80040416000fc095120808118020812e5410101c4004]))) (.tip (readPivot 165 167
  1 (-1) [] [0x1f812e001010524001])))) (.fork (.fork (.fork (.tip (readPivot 392 395 1 1 []
  [0x1703040800628001])) (.tip (readPivot 188 190 1 (-1) []
  [0x7e04a80040416000fc0951c080819c020812e541010304003]))) (.tip (readPivot 193 195 1 1 []
  [0xfc0970008082ca01f812e38101034c002]))) (.fork (.tip (readPivot 202 212 1 1 []
  [0x304080034c001])) (.tip (readPivot 233 284 1 (-1) []
  [0xfc08e12080820601f811c001010304002]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 397 399 1 1 [] [])) (.tip (readPivot 360 363 1 (-1) [] [0x1702fc08005a8001]))) (.tip
  (readPivot 17 19 1 (-1) [] [0x820470004040df00fc08900080804201f812e381010064003]))) (.fork (.fork
  (.tip (readPivot 389 391 1 (-1) [] [0x10408e12080831a020812e2410105f4002])) (.tip (readPivot 310
  312 1 1 [] [0x410238002020a3007e04b95040413b00fc0951c08081fc01f8112001010200004]))) (.tip
  (readPivot 362 364 1 1 [] [0x8204a89040418a01040951c08082f401f812e5410105bc003])))) (.fork (.fork
  (.fork (.tip (readPivot 98 26 1 1 [] [0x1703040800064001])) (.tip (readPivot 42 44 1 1 []
  [0x10409512080810001f812e5410100b4002]))) (.tip (readPivot 250 390 1 1 [] [0x1703040800614001])))
  (.fork (.tip (readPivot 50 57 1 1 [] [0xe030408000e0001])) (.tip (readPivot 254 256 1 (-1) []
  []))))) (.fork (.fork (.fork (.fork (.tip (readPivot 211 213 1 (-1) [] [])) (.tip (readPivot 218
  220 1 (-1) []
  [0x1f812a3810104d8041023848202073008204b9504040df00fc08e00080814001f81120010100e0005]))) (.tip
  (readPivot 138 141 1 (-1) [] [0x1702fc0800230001]))) (.fork (.fork (.tip (readPivot 352 298 1 (-1)
  [] [])) (.tip (readPivot 38 109 1 1 [] [0x15030408001b0001]))) (.tip (readPivot 126 129 1 1 []
  [0x1703040800200001])))) (.fork (.fork (.fork (.tip (readPivot 374 382 1 (-1) []
  [0x1702fc08005f4001])) (.tip (readPivot 160 162 1 1 [] [0xfc09500080828c01f812e541010294002])))
  (.tip (readPivot 133 135 1 1 [] [0x7e04480040418500fc0971208081a601f811c24101023c003]))) (.fork
  (.tip (readPivot 176 231 1 (-1) [] [0xe02fc0800398001])) (.tip (readPivot 184 194 1 (-1) []
  [0x2fc0800304001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 143 145 1 (-1) [] []))
  (.tip (readPivot 30 32 1 (-1) []
  [0x41023800202073007e04709040403801040951c0808054020812e541010084004]))) (.tip (readPivot 52 62 1
  1 [] [0xe030408000f4001]))) (.fork (.fork (.tip (readPivot 104 46 1 (-1) [] [0x1702fc08000b4001]))
  (.tip (readPivot 343 294 1 1 []
  [0x3f025c482020c2808204b8e040416f00fc08e0008082ca01f812e00101034c004]))) (.tip (readPivot 61 63 1
  (-1) [] [])))) (.fork (.fork (.fork (.tip (readPivot 8 31 1 1 [] [0xe03040800078001])) (.tip
  (readPivot 124 134 1 (-1) [] [0x1702fc0800214001]))) (.tip (readPivot 355 358 1 1 []
  [0x1703040800594001]))) (.fork (.tip (readPivot 140 142 1 1 [] [0x1f811c001010628001])) (.tip
  (readPivot 45 47 1 (-1) [] []))))) (.fork (.fork (.fork (.fork (.tip (readPivot 378 380 1 (-1) []
  [])) (.tip (readPivot 341 344 1 (-1) [] [0x1702fc080055c001]))) (.tip (readPivot 178 234 1 (-1) []
  [0xe02fc08003a4001]))) (.fork (.fork (.tip (readPivot 259 261 1 1 [] [])) (.tip (readPivot 338 292
  1 1 [] [0x1f812a2410106080410254702020b5007e04700040416001040972a08082ae01f812a001010338005])))
  (.tip (readPivot 182 189 1 (-1) [] [0x2fc08002f0001])))) (.fork (.fork (.fork (.tip (readPivot 148
  219 1 (-1) [] [0xe02fc0800368001])) (.tip (readPivot 223 225 1 1 []
  [0x3f025c7020209d80820470904040e900fc08e00080814a01f81120010100f4004]))) (.tip (readPivot 308 311
  1 (-1) [] [0x1702fc08004d8001]))) (.fork (.tip (readPivot 322 330 1 (-1) [] [0x1702fc0800524001]))
  (.tip (readPivot 326 328 1 (-1) [] [0x1040972a080829201f8112001010230002]))))))))

/-- The step that scans crossing 12. -/
noncomputable def step12 : Step where
  points := [17, 25]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x173264884])) (.tip ([0x93264884]))) (.tip ([0x193264884]))) (.fork (.fork (.tip
    ([0x153264884])) (.tip ([0x173264884]))) (.tip ([0x153264884])))) (.fork (.fork (.fork (.tip
    ([0x153264884])) (.tip ([0x173264884]))) (.tip ([0xe3264884]))) (.fork (.fork (.tip
    ([0x173264884])) (.tip ([0x193264884]))) (.tip ([0x173264884]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x193264884])) (.tip ([0x93264884]))) (.tip ([0x193264884]))) (.fork (.fork (.tip
    ([0x93264884])) (.tip ([0x173264884]))) (.tip ([0x193264884])))) (.fork (.fork (.fork (.tip
    ([0x193264884])) (.tip ([0x173264884]))) (.tip ([0x153264884]))) (.fork (.tip ([0x173264884]))
    (.tip ([0x3264884])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0xe3264884])) (.tip
    ([0x93264884]))) (.tip ([0x173264884]))) (.fork (.fork (.tip ([0x93264884])) (.tip
    ([0x173264884]))) (.tip ([0x193264884])))) (.fork (.fork (.fork (.tip ([0x173264884])) (.tip
    ([0x193264884]))) (.tip ([0x173264884]))) (.fork (.tip ([0x173264884])) (.tip
    ([0x193264884]))))) (.fork (.fork (.fork (.fork (.tip ([0x173264884])) (.tip ([0x173264884])))
    (.tip ([0x3264884]))) (.fork (.fork (.tip ([0x173264884])) (.tip ([0x173264884]))) (.tip
    ([0xe3264884])))) (.fork (.fork (.fork (.tip ([0x173264884])) (.tip ([0x173264884]))) (.tip
    ([0x173264884]))) (.fork (.tip ([0x193264884])) (.tip ([0x173264884]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0xe3264884])) (.tip ([0x173264884]))) (.tip ([0xe3264884]))) (.fork
    (.fork (.tip ([0x173264884])) (.tip ([0x173264884]))) (.tip ([0x193264884])))) (.fork (.fork
    (.fork (.tip ([0x193264884])) (.tip ([0x173264884]))) (.tip ([0x3264884]))) (.fork (.tip
    ([0x173264884])) (.tip ([0x193264884]))))) (.fork (.fork (.fork (.fork (.tip ([0x193264884]))
    (.tip ([0x153264884]))) (.tip ([0x193264884]))) (.fork (.fork (.tip ([0x173264884])) (.tip
    ([0x193264884]))) (.tip ([0x153264884])))) (.fork (.fork (.fork (.tip ([0x193264884])) (.tip
    ([0x173264884]))) (.tip ([0x3264884]))) (.fork (.tip ([0x193264884])) (.tip ([0x173264884]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x173264884])) (.tip ([0x173264884]))) (.tip
    ([0x3264884]))) (.fork (.fork (.tip ([0x93264884])) (.tip ([0x173264884]))) (.tip
    ([0x173264884])))) (.fork (.fork (.fork (.tip ([0xe3264884])) (.tip ([0x173264884]))) (.tip
    ([0x173264884]))) (.fork (.tip ([0x173264884])) (.tip ([0x173264884]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x193264884])) (.tip ([0x173264884]))) (.tip ([0x173264884]))) (.fork (.fork
    (.tip ([0x153264884])) (.tip ([0x193264884]))) (.tip ([0xe3264884])))) (.fork (.fork (.fork
    (.tip ([0x93264884])) (.tip ([0x173264884]))) (.tip ([0x173264884]))) (.fork (.tip
    ([0x173264884])) (.tip ([0x93264884])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0xe3264884])) (.tip ([0x153264884]))) (.tip ([0x173264884]))) (.fork (.fork (.tip
    ([0x173264884])) (.tip ([0x193264884]))) (.tip ([0x173264884])))) (.fork (.fork (.fork (.tip
    ([0x173264884])) (.tip ([0x153264884]))) (.tip ([0x173264884]))) (.fork (.fork (.tip
    ([0x193264884])) (.tip ([0x193264884]))) (.tip ([0x173264884]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x173264884])) (.tip ([0x173264884]))) (.tip ([0x173264884]))) (.fork (.fork (.tip
    ([0x153264884])) (.tip ([0x173264884]))) (.tip ([0x173264884])))) (.fork (.fork (.fork (.tip
    ([0x173264884])) (.tip ([0x193264884]))) (.tip ([0x173264884]))) (.fork (.tip ([0x173264884]))
    (.tip ([0x3264884])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0xe3264884])) (.tip
    ([0x93264884]))) (.tip ([0x3264884]))) (.fork (.fork (.tip ([0x173264884])) (.tip
    ([0x193264884]))) (.tip ([0x153264884])))) (.fork (.fork (.fork (.tip ([0xe3264884])) (.tip
    ([0x193264884]))) (.tip ([0x193264884]))) (.fork (.tip ([0x153264884])) (.tip
    ([0x153264884]))))) (.fork (.fork (.fork (.fork (.tip ([0x193264884])) (.tip ([0x193264884])))
    (.tip ([0x3264884]))) (.fork (.fork (.tip ([0x173264884])) (.tip ([0x193264884]))) (.tip
    ([0x173264884])))) (.fork (.fork (.fork (.tip ([0x93264884])) (.tip ([0x153264884]))) (.tip
    ([0x193264884]))) (.fork (.tip ([0x153264884])) (.tip ([0x173264884]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x173264884])) (.tip ([0x173264884]))) (.tip ([0xe3264884])))
    (.fork (.fork (.tip ([0x93264884])) (.tip ([0x193264884]))) (.tip ([0x173264884])))) (.fork
    (.fork (.fork (.tip ([0x193264884])) (.tip ([0x173264884]))) (.tip ([0x3264884]))) (.fork (.tip
    ([0x193264884])) (.tip ([0x173264884]))))) (.fork (.fork (.fork (.fork (.tip ([0x193264884]))
    (.tip ([0x173264884]))) (.tip ([0x173264884]))) (.fork (.fork (.tip ([0x153264884])) (.tip
    ([0x193264884]))) (.tip ([0x173264884])))) (.fork (.fork (.fork (.tip ([0x153264884])) (.tip
    ([0x193264884]))) (.tip ([0x3264884]))) (.fork (.tip ([0x173264884])) (.tip ([0x153264884]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x193264884])) (.tip ([0x93264884]))) (.tip
    ([0x173264884]))) (.fork (.fork (.tip ([0x173264884])) (.tip ([0x153264884]))) (.tip
    ([0x193264884])))) (.fork (.fork (.fork (.tip ([0x173264884])) (.tip ([0x153264884]))) (.tip
    ([0x193264884]))) (.fork (.tip ([0x153264884])) (.tip ([0x173264884]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x173264884])) (.tip ([0x193264884]))) (.tip ([0xe3264884]))) (.fork (.fork (.tip
    ([0x173264884])) (.tip ([0x173264884]))) (.tip ([0x153264884])))) (.fork (.fork (.fork (.tip
    ([0x173264884])) (.tip ([0x193264884]))) (.tip ([0x193264884]))) (.fork (.tip ([0x193264884]))
    (.tip ([0x173264884]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x173260884])) (.tip ([0x93260884]))) (.tip ([0x183260884]))) (.fork (.fork (.tip
    ([0x153260884])) (.tip ([0x173260884]))) (.tip ([0x153260884])))) (.fork (.fork (.fork (.tip
    ([0x153260884])) (.tip ([0x173260884]))) (.tip ([0xe3260884]))) (.fork (.fork (.tip
    ([0x173260884])) (.tip ([0x183260884]))) (.tip ([0x173260884]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x183260884])) (.tip ([0x93260884]))) (.tip ([0x183260884]))) (.fork (.fork (.tip
    ([0x93260884])) (.tip ([0x173260884]))) (.tip ([0x183260884])))) (.fork (.fork (.fork (.tip
    ([0x183260884])) (.tip ([0x173260884]))) (.tip ([0x153260884]))) (.fork (.tip ([0x173260884]))
    (.tip ([0x3260884])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0xe3260884])) (.tip
    ([0x93260884]))) (.tip ([0x173260884]))) (.fork (.fork (.tip ([0x93260884])) (.tip
    ([0x173260884]))) (.tip ([0x183260884])))) (.fork (.fork (.fork (.tip ([0x173260884])) (.tip
    ([0x183260884]))) (.tip ([0x173260884]))) (.fork (.tip ([0x173260884])) (.tip
    ([0x183260884]))))) (.fork (.fork (.fork (.fork (.tip ([0x173260884])) (.tip ([0x173260884])))
    (.tip ([0x3260884]))) (.fork (.fork (.tip ([0x173260884])) (.tip ([0x173260884]))) (.tip
    ([0xe3260884])))) (.fork (.fork (.fork (.tip ([0x173260884])) (.tip ([0x173260884]))) (.tip
    ([0x173260884]))) (.fork (.tip ([0x183260884])) (.tip ([0x173260884]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0xe3260884])) (.tip ([0x173260884]))) (.tip ([0xe3260884]))) (.fork
    (.fork (.tip ([0x173260884])) (.tip ([0x173260884]))) (.tip ([0x183260884])))) (.fork (.fork
    (.fork (.tip ([0x183260884])) (.tip ([0x173260884]))) (.tip ([0x3260884]))) (.fork (.tip
    ([0x173260884])) (.tip ([0x183260884]))))) (.fork (.fork (.fork (.fork (.tip ([0x183260884]))
    (.tip ([0x153260884]))) (.tip ([0x183260884]))) (.fork (.fork (.tip ([0x173260884])) (.tip
    ([0x183260884]))) (.tip ([0x153260884])))) (.fork (.fork (.fork (.tip ([0x183260884])) (.tip
    ([0x173260884]))) (.tip ([0x3260884]))) (.fork (.tip ([0x183260884])) (.tip ([0x173260884]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x173260884])) (.tip ([0x173260884]))) (.tip
    ([0x3260884]))) (.fork (.fork (.tip ([0x93260884])) (.tip ([0x173260884]))) (.tip
    ([0x173260884])))) (.fork (.fork (.fork (.tip ([0xe3260884])) (.tip ([0x173260884]))) (.tip
    ([0x173260884]))) (.fork (.tip ([0x173260884])) (.tip ([0x173260884]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x183260884])) (.tip ([0x173260884]))) (.tip ([0x173260884]))) (.fork (.fork
    (.tip ([0x153260884])) (.tip ([0x183260884]))) (.tip ([0xe3260884])))) (.fork (.fork (.fork
    (.tip ([0x93260884])) (.tip ([0x173260884]))) (.tip ([0x173260884]))) (.fork (.tip
    ([0x173260884])) (.tip ([0x93260884])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0xe3260884])) (.tip ([0x153260884]))) (.tip ([0x173260884]))) (.fork (.fork (.tip
    ([0x173260884])) (.tip ([0x183260884]))) (.tip ([0x173260884])))) (.fork (.fork (.fork (.tip
    ([0x173260884])) (.tip ([0x153260884]))) (.tip ([0x173260884]))) (.fork (.fork (.tip
    ([0x183260884])) (.tip ([0x183260884]))) (.tip ([0x173260884]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x173260884])) (.tip ([0x173260884]))) (.tip ([0x173260884]))) (.fork (.fork (.tip
    ([0x153260884])) (.tip ([0x173260884]))) (.tip ([0x173260884])))) (.fork (.fork (.fork (.tip
    ([0x173260884])) (.tip ([0x183260884]))) (.tip ([0x173260884]))) (.fork (.tip ([0x173260884]))
    (.tip ([0x3260884])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0xe3260884])) (.tip
    ([0x93260884]))) (.tip ([0x3260884]))) (.fork (.fork (.tip ([0x173260884])) (.tip
    ([0x183260884]))) (.tip ([0x153260884])))) (.fork (.fork (.fork (.tip ([0xe3260884])) (.tip
    ([0x183260884]))) (.tip ([0x183260884]))) (.fork (.tip ([0x153260884])) (.tip
    ([0x153260884]))))) (.fork (.fork (.fork (.fork (.tip ([0x183260884])) (.tip ([0x183260884])))
    (.tip ([0x3260884]))) (.fork (.fork (.tip ([0x173260884])) (.tip ([0x183260884]))) (.tip
    ([0x173260884])))) (.fork (.fork (.fork (.tip ([0x93260884])) (.tip ([0x153260884]))) (.tip
    ([0x183260884]))) (.fork (.tip ([0x153260884])) (.tip ([0x173260884]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x173260884])) (.tip ([0x173260884]))) (.tip ([0xe3260884])))
    (.fork (.fork (.tip ([0x93260884])) (.tip ([0x183260884]))) (.tip ([0x173260884])))) (.fork
    (.fork (.fork (.tip ([0x183260884])) (.tip ([0x173260884]))) (.tip ([0x3260884]))) (.fork (.tip
    ([0x183260884])) (.tip ([0x173260884]))))) (.fork (.fork (.fork (.fork (.tip ([0x183260884]))
    (.tip ([0x173260884]))) (.tip ([0x173260884]))) (.fork (.fork (.tip ([0x153260884])) (.tip
    ([0x183260884]))) (.tip ([0x173260884])))) (.fork (.fork (.fork (.tip ([0x153260884])) (.tip
    ([0x183260884]))) (.tip ([0x3260884]))) (.fork (.tip ([0x173260884])) (.tip ([0x153260884]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x183260884])) (.tip ([0x93260884]))) (.tip
    ([0x173260884]))) (.fork (.fork (.tip ([0x173260884])) (.tip ([0x153260884]))) (.tip
    ([0x183260884])))) (.fork (.fork (.fork (.tip ([0x173260884])) (.tip ([0x153260884]))) (.tip
    ([0x183260884]))) (.fork (.tip ([0x153260884])) (.tip ([0x173260884]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x173260884])) (.tip ([0x183260884]))) (.tip ([0xe3260884]))) (.fork (.fork (.tip
    ([0x173260884])) (.tip ([0x173260884]))) (.tip ([0x153260884])))) (.fork (.fork (.fork (.tip
    ([0x173260884])) (.tip ([0x183260884]))) (.tip ([0x183260884]))) (.fork (.tip ([0x183260884]))
    (.tip ([0x173260884])))))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip
    284)) (.tip 143)) (.fork (.fork (.tip 74) (.tip 355)) (.tip 214))) (.fork (.fork (.fork (.tip
    38) (.tip 318)) (.tip 178)) (.fork (.fork (.tip 106) (.tip 394)) (.tip 250)))) (.fork (.fork
    (.fork (.fork (.tip 17) (.tip 300)) (.tip 160)) (.fork (.fork (.tip 90) (.tip 374)) (.tip 233)))
    (.fork (.fork (.fork (.tip 56) (.tip 336)) (.tip 196)) (.fork (.tip 124) (.tip 268))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 8) (.tip 292)) (.tip 152)) (.fork (.fork (.tip 82) (.tip 365))
    (.tip 223))) (.fork (.fork (.fork (.tip 48) (.tip 326)) (.tip 186)) (.fork (.tip 116) (.tip
    259)))) (.fork (.fork (.fork (.fork (.tip 28) (.tip 308)) (.tip 170)) (.fork (.fork (.tip 98)
    (.tip 384)) (.tip 242))) (.fork (.fork (.fork (.tip 66) (.tip 346)) (.tip 204)) (.fork (.tip
    133) (.tip 276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 4) (.tip 288)) (.tip 148))
    (.fork (.fork (.tip 78) (.tip 360)) (.tip 218))) (.fork (.fork (.fork (.tip 42) (.tip 322))
    (.tip 182)) (.fork (.tip 111) (.tip 254)))) (.fork (.fork (.fork (.fork (.tip 22) (.tip 304))
    (.tip 165)) (.fork (.fork (.tip 94) (.tip 378)) (.tip 238))) (.fork (.fork (.fork (.tip 61)
    (.tip 341)) (.tip 200)) (.fork (.tip 128) (.tip 272))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 12) (.tip 296)) (.tip 156)) (.fork (.fork (.tip 86) (.tip 370)) (.tip 228))) (.fork (.fork
    (.fork (.tip 52) (.tip 332)) (.tip 191)) (.fork (.tip 120) (.tip 264)))) (.fork (.fork (.fork
    (.fork (.tip 33) (.tip 313)) (.tip 174)) (.fork (.fork (.tip 102) (.tip 389)) (.tip 246)))
    (.fork (.fork (.fork (.tip 70) (.tip 350)) (.tip 209)) (.fork (.tip 138) (.tip 280))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 2) (.tip 286)) (.tip 146)) (.fork (.fork (.tip
    76) (.tip 357)) (.tip 216))) (.fork (.fork (.fork (.tip 40) (.tip 320)) (.tip 180)) (.fork
    (.fork (.tip 108) (.tip 397)) (.tip 252)))) (.fork (.fork (.fork (.fork (.tip 20) (.tip 302))
    (.tip 163)) (.fork (.fork (.tip 92) (.tip 376)) (.tip 236))) (.fork (.fork (.fork (.tip 59)
    (.tip 338)) (.tip 198)) (.fork (.tip 126) (.tip 270))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 10) (.tip 294)) (.tip 154)) (.fork (.fork (.tip 84) (.tip 367)) (.tip 226))) (.fork (.fork
    (.fork (.tip 50) (.tip 329)) (.tip 188)) (.fork (.tip 118) (.tip 262)))) (.fork (.fork (.fork
    (.fork (.tip 30) (.tip 310)) (.tip 172)) (.fork (.fork (.tip 100) (.tip 386)) (.tip 244)))
    (.fork (.fork (.fork (.tip 68) (.tip 348)) (.tip 206)) (.fork (.tip 136) (.tip 278)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip 290)) (.tip 150)) (.fork (.fork (.tip 80)
    (.tip 362)) (.tip 221))) (.fork (.fork (.fork (.tip 45) (.tip 324)) (.tip 184)) (.fork (.tip
    113) (.tip 257)))) (.fork (.fork (.fork (.fork (.tip 25) (.tip 306)) (.tip 168)) (.fork (.fork
    (.tip 96) (.tip 381)) (.tip 240))) (.fork (.fork (.fork (.tip 64) (.tip 343)) (.tip 202)) (.fork
    (.tip 131) (.tip 274))))) (.fork (.fork (.fork (.fork (.fork (.tip 14) (.tip 298)) (.tip 158))
    (.fork (.fork (.tip 88) (.tip 372)) (.tip 230))) (.fork (.fork (.fork (.tip 54) (.tip 334))
    (.tip 193)) (.fork (.tip 122) (.tip 266)))) (.fork (.fork (.fork (.fork (.tip 36) (.tip 315))
    (.tip 176)) (.fork (.fork (.tip 104) (.tip 392)) (.tip 248))) (.fork (.fork (.fork (.tip 72)
    (.tip 352)) (.tip 211)) (.fork (.tip 140) (.tip 282)))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 1) (.tip 285)) (.tip 145)) (.fork (.fork (.tip 75) (.tip 356)) (.tip
    215))) (.fork (.fork (.fork (.tip 39) (.tip 319)) (.tip 179)) (.fork (.fork (.tip 107) (.tip
    396)) (.tip 251)))) (.fork (.fork (.fork (.fork (.tip 19) (.tip 301)) (.tip 162)) (.fork (.fork
    (.tip 91) (.tip 375)) (.tip 235))) (.fork (.fork (.fork (.tip 58) (.tip 337)) (.tip 197)) (.fork
    (.tip 125) (.tip 269))))) (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip 293)) (.tip 153))
    (.fork (.fork (.tip 83) (.tip 366)) (.tip 225))) (.fork (.fork (.fork (.tip 49) (.tip 328))
    (.tip 187)) (.fork (.tip 117) (.tip 261)))) (.fork (.fork (.fork (.fork (.tip 29) (.tip 309))
    (.tip 171)) (.fork (.fork (.tip 99) (.tip 385)) (.tip 243))) (.fork (.fork (.fork (.tip 67)
    (.tip 347)) (.tip 205)) (.fork (.tip 135) (.tip 277)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 5) (.tip 289)) (.tip 149)) (.fork (.fork (.tip 79) (.tip 361)) (.tip 220))) (.fork
    (.fork (.fork (.tip 44) (.tip 323)) (.tip 183)) (.fork (.tip 112) (.tip 256)))) (.fork (.fork
    (.fork (.fork (.tip 24) (.tip 305)) (.tip 167)) (.fork (.fork (.tip 95) (.tip 380)) (.tip 239)))
    (.fork (.fork (.fork (.tip 63) (.tip 342)) (.tip 201)) (.fork (.tip 130) (.tip 273))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 13) (.tip 297)) (.tip 157)) (.fork (.fork (.tip 87) (.tip
    371)) (.tip 229))) (.fork (.fork (.fork (.tip 53) (.tip 333)) (.tip 192)) (.fork (.tip 121)
    (.tip 265)))) (.fork (.fork (.fork (.fork (.tip 35) (.tip 314)) (.tip 175)) (.fork (.fork (.tip
    103) (.tip 391)) (.tip 247))) (.fork (.fork (.fork (.tip 71) (.tip 351)) (.tip 210)) (.fork
    (.tip 139) (.tip 281))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip
    287)) (.tip 147)) (.fork (.fork (.tip 77) (.tip 359)) (.tip 217))) (.fork (.fork (.fork (.tip
    41) (.tip 321)) (.tip 181)) (.fork (.fork (.tip 110) (.tip 399)) (.tip 253)))) (.fork (.fork
    (.fork (.fork (.tip 21) (.tip 303)) (.tip 164)) (.fork (.fork (.tip 93) (.tip 377)) (.tip 237)))
    (.fork (.fork (.fork (.tip 60) (.tip 340)) (.tip 199)) (.fork (.tip 127) (.tip 271))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 11) (.tip 295)) (.tip 155)) (.fork (.fork (.tip 85) (.tip
    369)) (.tip 227))) (.fork (.fork (.fork (.tip 51) (.tip 331)) (.tip 190)) (.fork (.tip 119)
    (.tip 263)))) (.fork (.fork (.fork (.fork (.tip 32) (.tip 312)) (.tip 173)) (.fork (.fork (.tip
    101) (.tip 388)) (.tip 245))) (.fork (.fork (.fork (.tip 69) (.tip 349)) (.tip 208)) (.fork
    (.tip 137) (.tip 279)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 7) (.tip 291)) (.tip
    151)) (.fork (.fork (.tip 81) (.tip 364)) (.tip 222))) (.fork (.fork (.fork (.tip 47) (.tip
    325)) (.tip 185)) (.fork (.tip 115) (.tip 258)))) (.fork (.fork (.fork (.fork (.tip 27) (.tip
    307)) (.tip 169)) (.fork (.fork (.tip 97) (.tip 383)) (.tip 241))) (.fork (.fork (.fork (.tip
    65) (.tip 345)) (.tip 203)) (.fork (.tip 132) (.tip 275))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 16) (.tip 299)) (.tip 159)) (.fork (.fork (.tip 89) (.tip 373)) (.tip 232))) (.fork (.fork
    (.fork (.tip 55) (.tip 335)) (.tip 195)) (.fork (.tip 123) (.tip 267)))) (.fork (.fork (.fork
    (.fork (.tip 37) (.tip 317)) (.tip 177)) (.fork (.fork (.tip 105) (.tip 393)) (.tip 249)))
    (.fork (.fork (.fork (.tip 73) (.tip 354)) (.tip 213)) (.fork (.tip 142) (.tip 283))))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 0) (.tip 3664)) (.fork (.tip 1856) (.tip 5504))) (.fork (.fork (.tip 864) (.tip 4640))
    (.tip 2768))) (.fork (.fork (.fork (.tip 432) (.tip 4160)) (.tip 2304)) (.fork (.fork (.tip
    1376) (.tip 5088)) (.tip 3201)))) (.fork (.fork (.fork (.fork (.tip 240) (.tip 3904)) (.tip
    2049)) (.fork (.fork (.tip 1120) (.tip 4864)) (.tip 2992))) (.fork (.fork (.fork (.tip 640)
    (.tip 4416)) (.tip 2528)) (.fork (.fork (.tip 1616) (.tip 5281)) (.tip 3424))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 128) (.tip 3776)) (.fork (.tip 1952) (.tip 5600))) (.fork (.fork
    (.tip 992) (.tip 4752)) (.tip 2880))) (.fork (.fork (.fork (.tip 544) (.tip 4288)) (.tip 2400))
    (.fork (.fork (.tip 1504) (.tip 5184)) (.tip 3312)))) (.fork (.fork (.fork (.fork (.tip 336)
    (.tip 4032)) (.tip 2176)) (.fork (.fork (.tip 1248) (.tip 4961)) (.tip 3104))) (.fork (.fork
    (.fork (.tip 768) (.tip 4528)) (.tip 2656)) (.fork (.fork (.tip 1728) (.tip 5408)) (.tip
    3552)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 64) (.tip 3713)) (.fork (.tip 1904)
    (.tip 5552))) (.fork (.fork (.tip 928) (.tip 4704)) (.tip 2816))) (.fork (.fork (.fork (.tip
    480) (.tip 4224)) (.tip 2352)) (.fork (.fork (.tip 1440) (.tip 5136)) (.tip 3264)))) (.fork
    (.fork (.fork (.fork (.tip 288) (.tip 3968)) (.tip 2112)) (.fork (.fork (.tip 1184) (.tip 4912))
    (.tip 3041))) (.fork (.fork (.fork (.tip 704) (.tip 4480)) (.tip 2592)) (.fork (.fork (.tip
    1664) (.tip 5344)) (.tip 3488))))) (.fork (.fork (.fork (.fork (.fork (.tip 192) (.tip 3840))
    (.fork (.tip 2016) (.tip 5648))) (.fork (.fork (.tip 1056) (.tip 4800)) (.tip 2944))) (.fork
    (.fork (.fork (.tip 592) (.tip 4352)) (.tip 2464)) (.fork (.fork (.tip 1568) (.tip 5232)) (.tip
    3360)))) (.fork (.fork (.fork (.fork (.tip 384) (.tip 4096)) (.tip 2240)) (.fork (.fork (.tip
    1312) (.tip 5024)) (.tip 3152))) (.fork (.fork (.fork (.tip 816) (.tip 4577)) (.tip 2720))
    (.fork (.fork (.tip 1792) (.tip 5456)) (.tip 3616))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 32) (.tip 3696)) (.fork (.tip 1872) (.tip 5536))) (.fork (.fork (.tip 896)
    (.tip 4672)) (.tip 2785))) (.fork (.fork (.fork (.tip 449) (.tip 4192)) (.tip 2320)) (.fork
    (.fork (.tip 1408) (.tip 5104)) (.tip 3232)))) (.fork (.fork (.fork (.fork (.tip 257) (.tip
    3936)) (.tip 2080)) (.fork (.fork (.tip 1152) (.tip 4896)) (.tip 3024))) (.fork (.fork (.fork
    (.tip 672) (.tip 4448)) (.tip 2560)) (.fork (.fork (.tip 1633) (.tip 5312)) (.tip 3456)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 160) (.tip 3808)) (.fork (.tip 1984) (.tip 5632)))
    (.fork (.fork (.tip 1024) (.tip 4769)) (.tip 2912))) (.fork (.fork (.fork (.tip 576) (.tip
    4320)) (.tip 2432)) (.fork (.fork (.tip 1536) (.tip 5216)) (.tip 3329)))) (.fork (.fork (.fork
    (.fork (.tip 353) (.tip 4064)) (.tip 2208)) (.fork (.fork (.tip 1280) (.tip 4992)) (.tip 3136)))
    (.fork (.fork (.fork (.tip 784) (.tip 4560)) (.tip 2688)) (.fork (.fork (.tip 1760) (.tip 5440))
    (.tip 3584)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 96) (.tip 3744)) (.fork (.tip
    1921) (.tip 5569))) (.fork (.fork (.tip 960) (.tip 4736)) (.tip 2848))) (.fork (.fork (.fork
    (.tip 512) (.tip 4256)) (.tip 2369)) (.fork (.fork (.tip 1472) (.tip 5153)) (.tip 3296))))
    (.fork (.fork (.fork (.fork (.tip 320) (.tip 4000)) (.tip 2144)) (.fork (.fork (.tip 1216) (.tip
    4944)) (.tip 3072))) (.fork (.fork (.fork (.tip 736) (.tip 4512)) (.tip 2624)) (.fork (.fork
    (.tip 1696) (.tip 5376)) (.tip 3520))))) (.fork (.fork (.fork (.fork (.fork (.tip 224) (.tip
    3872)) (.fork (.tip 2032) (.tip 5665))) (.fork (.fork (.tip 1088) (.tip 4832)) (.tip 2976)))
    (.fork (.fork (.fork (.tip 609) (.tip 4384)) (.tip 2496)) (.fork (.fork (.tip 1584) (.tip 5264))
    (.tip 3392)))) (.fork (.fork (.fork (.fork (.tip 416) (.tip 4128)) (.tip 2272)) (.fork (.fork
    (.tip 1344) (.tip 5056)) (.tip 3184))) (.fork (.fork (.fork (.tip 833) (.tip 4608)) (.tip 2736))
    (.fork (.fork (.tip 1824) (.tip 5473)) (.tip 3648)))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 16) (.tip 3680)) (.fork (.tip 1857) (.tip 5520))) (.fork (.fork (.tip
    880) (.tip 4656)) (.tip 2784))) (.fork (.fork (.fork (.tip 448) (.tip 4176)) (.tip 2305)) (.fork
    (.fork (.tip 1392) (.tip 5089)) (.tip 3216)))) (.fork (.fork (.fork (.fork (.tip 256) (.tip
    3920)) (.tip 2064)) (.fork (.fork (.tip 1136) (.tip 4880)) (.tip 3008))) (.fork (.fork (.fork
    (.tip 656) (.tip 4432)) (.tip 2544)) (.fork (.fork (.tip 1632) (.tip 5296)) (.tip 3440)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 144) (.tip 3792)) (.fork (.tip 1968) (.tip 5616)))
    (.fork (.fork (.tip 1008) (.tip 4768)) (.tip 2896))) (.fork (.fork (.fork (.tip 560) (.tip
    4304)) (.tip 2416)) (.fork (.fork (.tip 1520) (.tip 5200)) (.tip 3328)))) (.fork (.fork (.fork
    (.fork (.tip 352) (.tip 4048)) (.tip 2192)) (.fork (.fork (.tip 1264) (.tip 4976)) (.tip 3120)))
    (.fork (.fork (.fork (.tip 769) (.tip 4544)) (.tip 2672)) (.fork (.fork (.tip 1744) (.tip 5424))
    (.tip 3568)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 80) (.tip 3728)) (.fork (.tip
    1920) (.tip 5568))) (.fork (.fork (.tip 944) (.tip 4720)) (.tip 2832))) (.fork (.fork (.fork
    (.tip 496) (.tip 4240)) (.tip 2368)) (.fork (.fork (.tip 1456) (.tip 5152)) (.tip 3280))))
    (.fork (.fork (.fork (.fork (.tip 304) (.tip 3984)) (.tip 2128)) (.fork (.fork (.tip 1200) (.tip
    4928)) (.tip 3056))) (.fork (.fork (.fork (.tip 720) (.tip 4496)) (.tip 2608)) (.fork (.fork
    (.tip 1680) (.tip 5360)) (.tip 3504))))) (.fork (.fork (.fork (.fork (.fork (.tip 208) (.tip
    3856)) (.fork (.tip 2017) (.tip 5664))) (.fork (.fork (.tip 1072) (.tip 4816)) (.tip 2960)))
    (.fork (.fork (.fork (.tip 608) (.tip 4368)) (.tip 2480)) (.fork (.fork (.tip 1569) (.tip 5248))
    (.tip 3376)))) (.fork (.fork (.fork (.fork (.tip 400) (.tip 4112)) (.tip 2256)) (.fork (.fork
    (.tip 1328) (.tip 5040)) (.tip 3168))) (.fork (.fork (.fork (.tip 832) (.tip 4592)) (.tip 2721))
    (.fork (.fork (.tip 1808) (.tip 5472)) (.tip 3632))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 48) (.tip 3712)) (.fork (.tip 1888) (.tip 5537))) (.fork (.fork (.tip 912)
    (.tip 4688)) (.tip 2800))) (.fork (.fork (.fork (.tip 464) (.tip 4208)) (.tip 2336)) (.fork
    (.fork (.tip 1424) (.tip 5120)) (.tip 3248)))) (.fork (.fork (.fork (.fork (.tip 272) (.tip
    3952)) (.tip 2096)) (.fork (.fork (.tip 1168) (.tip 4897)) (.tip 3040))) (.fork (.fork (.fork
    (.tip 688) (.tip 4464)) (.tip 2576)) (.fork (.fork (.tip 1648) (.tip 5328)) (.tip 3472)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 176) (.tip 3824)) (.fork (.tip 2000) (.tip 5633)))
    (.fork (.fork (.tip 1040) (.tip 4784)) (.tip 2928))) (.fork (.fork (.fork (.tip 577) (.tip
    4336)) (.tip 2448)) (.fork (.fork (.tip 1552) (.tip 5217)) (.tip 3344)))) (.fork (.fork (.fork
    (.fork (.tip 368) (.tip 4080)) (.tip 2224)) (.fork (.fork (.tip 1296) (.tip 5008)) (.tip 3137)))
    (.fork (.fork (.fork (.tip 800) (.tip 4576)) (.tip 2704)) (.fork (.fork (.tip 1776) (.tip 5441))
    (.tip 3600)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 112) (.tip 3760)) (.fork (.tip
    1936) (.tip 5584))) (.fork (.fork (.tip 976) (.tip 4737)) (.tip 2864))) (.fork (.fork (.fork
    (.tip 528) (.tip 4272)) (.tip 2384)) (.fork (.fork (.tip 1488) (.tip 5168)) (.tip 3297))))
    (.fork (.fork (.fork (.fork (.tip 321) (.tip 4016)) (.tip 2160)) (.fork (.fork (.tip 1232) (.tip
    4960)) (.tip 3088))) (.fork (.fork (.fork (.tip 752) (.tip 4513)) (.tip 2640)) (.fork (.fork
    (.tip 1712) (.tip 5392)) (.tip 3536))))) (.fork (.fork (.fork (.fork (.fork (.tip 225) (.tip
    3888)) (.fork (.tip 2048) (.tip 5680))) (.fork (.fork (.tip 1104) (.tip 4848)) (.tip 2977)))
    (.fork (.fork (.fork (.tip 624) (.tip 4400)) (.tip 2512)) (.fork (.fork (.tip 1600) (.tip 5280))
    (.tip 3408)))) (.fork (.fork (.fork (.fork (.tip 417) (.tip 4144)) (.tip 2288)) (.fork (.fork
    (.tip 1360) (.tip 5072)) (.tip 3200))) (.fork (.fork (.fork (.tip 848) (.tip 4624)) (.tip 2752))
    (.fork (.fork (.tip 1840) (.tip 5488)) (.tip 3649))))))))) σ)
  numSlots := 400
  kept := Store.get step12Kept
  numPivots := 88
  pivot := Store.get step12Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    0) (.tip 173)) (.fork (.tip 229) (.tip 199))) (.fork (.fork (.tip 81) (.tip 145)) (.tip 333)))
    (.fork (.fork (.fork (.tip 203) (.tip 19)) (.tip 232)) (.fork (.fork (.tip 37) (.tip 64)) (.tip
    86)))) (.fork (.fork (.fork (.fork (.tip 74) (.tip 483)) (.tip 110)) (.fork (.fork (.tip 126)
    (.tip 603)) (.tip 360))) (.fork (.fork (.fork (.tip 57) (.tip 558)) (.tip 88)) (.fork (.fork
    (.tip 198) (.tip 134)) (.tip 414))))) (.fork (.fork (.fork (.fork (.fork (.tip 34) (.tip 459))
    (.fork (.tip 234) (.tip 43))) (.fork (.fork (.tip 105) (.tip 191)) (.tip 121))) (.fork (.fork
    (.fork (.tip 51) (.tip 540)) (.tip 282)) (.fork (.fork (.tip 58) (.tip 196)) (.tip 396))))
    (.fork (.fork (.fork (.fork (.tip 104) (.tip 170)) (.tip 255)) (.fork (.fork (.tip 150) (.tip
    215)) (.tip 372))) (.fork (.fork (.fork (.tip 223) (.tip 245)) (.tip 184)) (.fork (.fork (.tip
    210) (.tip 97)) (.tip 438)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 25) (.tip 176))
    (.fork (.tip 231) (.tip 152))) (.fork (.fork (.tip 93) (.tip 588)) (.tip 336))) (.fork (.fork
    (.fork (.tip 42) (.tip 263)) (.tip 279)) (.fork (.fork (.tip 180) (.tip 636)) (.tip 390))))
    (.fork (.fork (.fork (.fork (.tip 30) (.tip 495)) (.tip 46)) (.fork (.fork (.tip 138) (.tip
    609)) (.tip 92))) (.fork (.fork (.fork (.tip 106) (.tip 142)) (.tip 312)) (.fork (.fork (.tip
    201) (.tip 654)) (.tip 426))))) (.fork (.fork (.fork (.fork (.fork (.tip 24) (.tip 471)) (.fork
    (.tip 82) (.tip 14))) (.fork (.fork (.tip 109) (.tip 594)) (.tip 354))) (.fork (.fork (.fork
    (.tip 221) (.tip 32)) (.tip 294)) (.fork (.fork (.tip 259) (.tip 149)) (.tip 402)))) (.fork
    (.fork (.fork (.fork (.tip 36) (.tip 188)) (.tip 267)) (.fork (.fork (.tip 162) (.tip 624))
    (.tip 209))) (.fork (.fork (.fork (.tip 78) (.tip 212)) (.tip 235)) (.fork (.fork (.tip 226)
    (.tip 23)) (.tip 241))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 7) (.tip
    450)) (.fork (.tip 230) (.tip 151))) (.fork (.fork (.tip 87) (.tip 94)) (.tip 185))) (.fork
    (.fork (.fork (.tip 56) (.tip 528)) (.tip 233)) (.fork (.fork (.tip 28) (.tip 633)) (.tip
    384)))) (.fork (.fork (.fork (.fork (.tip 26) (.tip 489)) (.tip 243)) (.fork (.fork (.tip 132)
    (.tip 262)) (.tip 366))) (.fork (.fork (.fork (.tip 76) (.tip 211)) (.tip 118)) (.fork (.fork
    (.tip 182) (.tip 648)) (.tip 420))))) (.fork (.fork (.fork (.fork (.fork (.tip 55) (.tip 465))
    (.fork (.tip 112) (.tip 13))) (.fork (.fork (.tip 111) (.tip 95)) (.tip 91))) (.fork (.fork
    (.fork (.tip 220) (.tip 65)) (.tip 288)) (.fork (.fork (.tip 192) (.tip 148)) (.tip 119))))
    (.fork (.fork (.fork (.fork (.tip 29) (.tip 510)) (.tip 261)) (.fork (.fork (.tip 156) (.tip
    618)) (.tip 208))) (.fork (.fork (.fork (.tip 224) (.tip 573)) (.tip 324)) (.fork (.fork (.tip
    216) (.tip 22)) (.tip 124)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 12) (.tip 453))
    (.fork (.tip 227) (.tip 125))) (.fork (.fork (.tip 99) (.tip 190)) (.tip 342))) (.fork (.fork
    (.fork (.tip 256) (.tip 251)) (.tip 116)) (.fork (.fork (.tip 79) (.tip 131)) (.tip 169))))
    (.fork (.fork (.fork (.fork (.tip 103) (.tip 501)) (.tip 85)) (.fork (.fork (.tip 144) (.tip
    612)) (.tip 62))) (.fork (.fork (.fork (.tip 69) (.tip 244)) (.tip 166)) (.fork (.fork (.tip
    157) (.tip 40)) (.tip 432))))) (.fork (.fork (.fork (.fork (.fork (.tip 73) (.tip 477)) (.fork
    (.tip 83) (.tip 20))) (.fork (.fork (.tip 120) (.tip 253)) (.tip 61))) (.fork (.fork (.fork
    (.tip 59) (.tip 552)) (.tip 300)) (.fork (.fork (.tip 260) (.tip 645)) (.tip 408)))) (.fork
    (.fork (.fork (.fork (.tip 202) (.tip 519)) (.tip 273)) (.fork (.fork (.tip 168) (.tip 193))
    (.tip 381))) (.fork (.fork (.fork (.tip 107) (.tip 576)) (.tip 236)) (.fork (.fork (.tip 160)
    (.tip 41)) (.tip 172)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 3)
    (.tip 175)) (.fork (.tip 161) (.tip 666))) (.fork (.fork (.tip 84) (.tip 582)) (.tip 139)))
    (.fork (.fork (.fork (.tip 217) (.tip 525)) (.tip 158)) (.fork (.fork (.tip 174) (.tip 194))
    (.tip 239)))) (.fork (.fork (.fork (.fork (.tip 100) (.tip 486)) (.tip 11)) (.fork (.fork (.tip
    129) (.tip 606)) (.tip 363))) (.fork (.fork (.fork (.tip 60) (.tip 561)) (.tip 306)) (.fork
    (.fork (.tip 205) (.tip 50)) (.tip 417))))) (.fork (.fork (.fork (.fork (.fork (.tip 18) (.tip
    462)) (.fork (.tip 237) (.tip 669))) (.fork (.fork (.tip 108) (.tip 127)) (.tip 348))) (.fork
    (.fork (.fork (.tip 54) (.tip 543)) (.tip 285)) (.fork (.fork (.tip 189) (.tip 642)) (.tip
    187)))) (.fork (.fork (.fork (.fork (.tip 67) (.tip 507)) (.tip 258)) (.fork (.fork (.tip 153)
    (.tip 615)) (.tip 375))) (.fork (.fork (.fork (.tip 77) (.tip 570)) (.tip 321)) (.fork (.fork
    (.tip 213) (.tip 663)) (.tip 441)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip
    71)) (.fork (.tip 136) (.tip 52))) (.fork (.fork (.tip 96) (.tip 591)) (.tip 339))) (.fork
    (.fork (.fork (.tip 45) (.tip 534)) (.tip 163)) (.fork (.fork (.tip 183) (.tip 31)) (.tip
    393)))) (.fork (.fork (.fork (.fork (.tip 33) (.tip 498)) (.tip 249)) (.fork (.fork (.tip 141)
    (.tip 214)) (.tip 17))) (.fork (.fork (.fork (.tip 66) (.tip 567)) (.tip 315)) (.fork (.fork
    (.tip 204) (.tip 657)) (.tip 429))))) (.fork (.fork (.fork (.fork (.fork (.tip 27) (.tip 474))
    (.fork (.tip 113) (.tip 4))) (.fork (.fork (.tip 117) (.tip 597)) (.tip 357))) (.fork (.fork
    (.fork (.tip 178) (.tip 549)) (.tip 297)) (.fork (.fork (.tip 257) (.tip 133)) (.tip 405))))
    (.fork (.fork (.fork (.fork (.tip 39) (.tip 516)) (.tip 270)) (.fork (.fork (.tip 165) (.tip
    627)) (.tip 378))) (.fork (.fork (.fork (.tip 154) (.tip 248)) (.tip 167)) (.fork (.fork (.tip
    222) (.tip 1)) (.tip 447))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip
    70)) (.fork (.tip 228) (.tip 200))) (.fork (.fork (.tip 90) (.tip 585)) (.tip 140))) (.fork
    (.fork (.fork (.tip 218) (.tip 531)) (.tip 115)) (.fork (.fork (.tip 177) (.tip 130)) (.tip
    387)))) (.fork (.fork (.fork (.fork (.tip 101) (.tip 492)) (.tip 246)) (.fork (.fork (.tip 135)
    (.tip 254)) (.tip 16))) (.fork (.fork (.fork (.tip 63) (.tip 564)) (.tip 309)) (.fork (.fork
    (.tip 206) (.tip 651)) (.tip 423))))) (.fork (.fork (.fork (.fork (.fork (.tip 21) (.tip 468))
    (.fork (.tip 240) (.tip 44))) (.fork (.fork (.tip 114) (.tip 128)) (.tip 351))) (.fork (.fork
    (.fork (.tip 80) (.tip 546)) (.tip 291)) (.fork (.fork (.tip 195) (.tip 197)) (.tip 399))))
    (.fork (.fork (.fork (.fork (.tip 68) (.tip 513)) (.tip 264)) (.fork (.fork (.tip 159) (.tip
    621)) (.tip 47))) (.fork (.fork (.fork (.tip 75) (.tip 247)) (.tip 327)) (.fork (.fork (.tip
    219) (.tip 98)) (.tip 444)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 456))
    (.fork (.tip 137) (.tip 53))) (.fork (.fork (.tip 102) (.tip 146)) (.tip 345))) (.fork (.fork
    (.fork (.tip 48) (.tip 537)) (.tip 164)) (.fork (.fork (.tip 186) (.tip 639)) (.tip 89))))
    (.fork (.fork (.fork (.fork (.tip 38) (.tip 504)) (.tip 252)) (.fork (.fork (.tip 147) (.tip
    250)) (.tip 369))) (.fork (.fork (.fork (.tip 72) (.tip 143)) (.tip 318)) (.fork (.fork (.tip
    207) (.tip 660)) (.tip 435))))) (.fork (.fork (.fork (.fork (.fork (.tip 8) (.tip 480)) (.fork
    (.tip 10) (.tip 5))) (.fork (.fork (.tip 123) (.tip 600)) (.tip 122))) (.fork (.fork (.fork
    (.tip 179) (.tip 555)) (.tip 303)) (.fork (.fork (.tip 181) (.tip 49)) (.tip 411)))) (.fork
    (.fork (.fork (.fork (.tip 35) (.tip 522)) (.tip 276)) (.fork (.fork (.tip 171) (.tip 630))
    (.tip 238))) (.fork (.fork (.fork (.tip 155) (.tip 579)) (.tip 330)) (.fork (.fork (.tip 225)
    (.tip 2)) (.tip 242))))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x113318c192ebcaa722687211270010])) (.tip ([0x113318c2f2e68a9c2284719129c010]))) (.tip
    ([0x113318c1c2e68a99229c72f1284010]))) (.fork (.fork (.tip ([0x113318c1a2e64a9c229c72f1284010]))
    (.tip ([0x113318c192e68aa1229c71c12bc010]))) (.tip ([0x113318c1a2e64aa722bc71c1284010]))))
    (.fork (.fork (.fork (.tip ([0x113318c1a2e64aaf229c71c1284010])) (.tip
    ([0x113318c192e68a9c229c72112bc010]))) (.tip ([0x113318c2f2e68aa1226471c129c010]))) (.fork
    (.fork (.tip ([0x113318c192ebca9a229c71c1284010])) (.tip ([0x113318c1a2e70a99228472f129c010])))
    (.tip ([0x113318c192e68a9c22bc721129c010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x113318c2f2e68a99229c7211270010])) (.tip ([0x113318c212e68a9c229c71912bc010]))) (.tip
    ([0x113318c1a2ebca99229c7211270010]))) (.fork (.fork (.tip ([0x113318c2f2e68a9c229c7191284010]))
    (.tip ([0x113318c192e68aa122bc71c129c010]))) (.tip ([0x113318c2f2e68a99228471c129c010]))))
    (.fork (.fork (.fork (.tip ([0x113318c1a2ebca9922707271284010])) (.tip
    ([0x113318c192e84a9a22bc71c129c010]))) (.tip ([0x113318c1a2e64aaf229c71c1284010]))) (.fork (.tip
    ([0x113318c192e68a9c22bc7271284010])) (.tip ([0x113318c1a2ebca9c229c7211264010])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x113318c1a2ebcaa7226471c1284010])) (.tip
    ([0x113318c1a2e84a9c22bc719129c010]))) (.tip ([0x113318c192ebca9c229c7211268010]))) (.fork
    (.fork (.tip ([0x113318c272e68a9c22bc7191284010])) (.tip ([0x113318c192e68aaf228471c129c010])))
    (.tip ([0x113318c2f2e68a992270721129c010])))) (.fork (.fork (.fork (.tip
    ([0x113318c192ebca9c22687271284010])) (.tip ([0x113318c1a2e70a99229c72112bc010]))) (.tip
    ([0x113318c192ebca9a229c71c1284010]))) (.fork (.tip ([0x113318c192e68aaf229c7211270010])) (.tip
    ([0x113318c2f2e68a992270721129c010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x113318c192ebca9a229c71c1284010])) (.tip ([0x113318c192e70a9a22bc721129c010]))) (.tip
    ([0x113318c1a2e9ca9c22bc7211264010]))) (.fork (.fork (.tip ([0x113318c192e68aa722bc7211270010]))
    (.tip ([0x113318c192e70a9a22bc721129c010]))) (.tip ([0x113318c1a2ebca9c2264721129c010]))))
    (.fork (.fork (.fork (.tip ([0x113318c192ebca9c229c71a1284010])) (.tip
    ([0x113318c192e68aa1229c71c12bc010]))) (.tip ([0x113318c192e9ca9a22bc71c1284010]))) (.fork (.tip
    ([0x113318c1c2e68a9922bc7271284010])) (.tip ([0x113318c192e68a9c229c72112bc010]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x113318c2f2e68aa722647211270010])) (.tip
    ([0x113318c192e68a9c228472f129c010]))) (.tip ([0x113318c1a2ebca9c2264721129c010]))) (.fork
    (.fork (.tip ([0x113318c192e9ca9c22bc71a1284010])) (.tip ([0x113318c192ebca9a228471c129c010])))
    (.tip ([0x113318c1a2ebca992270721129c010])))) (.fork (.fork (.fork (.tip
    ([0x113318c1a2e9ca9922bc71c1284010])) (.tip ([0x113318c192e68a9c229c72112bc010]))) (.tip
    ([0x113318c1a2ebcaa1229c71c1264010]))) (.fork (.tip ([0x113318c192e68aaf229c71c1284010])) (.tip
    ([0x113318c1a2ebca992270721129c010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x113318c1a2e9ca9922bc7211270010])) (.tip ([0x113318c1a2e64a9c22bc721129c010]))) (.tip
    ([0x113318c2f2e68a99229c7211270010]))) (.fork (.fork (.tip ([0x113318c192e68aa722bc7211270010]))
    (.tip ([0x113318c1a2e84a9922bc71c129c010]))) (.tip ([0x113318c1a2e64aaf228471c129c010]))))
    (.fork (.fork (.fork (.tip ([0x113318c2f2e68a9922707271284010])) (.tip
    ([0x113318c192e68aa122bc71c129c010]))) (.tip ([0x113318c1a2e9caa122bc71c1264010]))) (.fork (.tip
    ([0x113318c1a2e70a9922bc7271284010])) (.tip ([0x113318c192e68a9c229c72112bc010])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x113318c192ebca9a229c7211270010])) (.tip
    ([0x113318c192e84a9c229c71a12bc010]))) (.tip ([0x113318c2f2e68a9c229c7211264010]))) (.fork
    (.fork (.tip ([0x113318c1a2ebca9c229c7191284010])) (.tip ([0x113318c192e68aa122bc71c129c010])))
    (.tip ([0x113318c192ebca9a228471c129c010])))) (.fork (.fork (.fork (.tip
    ([0x113318c2f2e68a9c22647271284010])) (.tip ([0x113318c192e68aa122bc71c129c010]))) (.tip
    ([0x113318c192e68aaf229c71c1284010]))) (.fork (.tip ([0x113318c192e68a9c22bc7271284010])) (.tip
    ([0x113318c192e68a9c22bc721129c010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x113318c2f2e68a99229c71c1284010])) (.tip ([0x113318c192e68a9c22bc721129c010]))) (.tip
    ([0x113318c192ebcaa1226871c129c010]))) (.fork (.fork (.tip ([0x113318c1a2e64aa722bc71c1284010]))
    (.tip ([0x113318c1c2e68a9922bc721129c010]))) (.tip ([0x113318c2f2e68a9c2264721129c010]))))
    (.fork (.fork (.fork (.tip ([0x113318c2f2e68a9c229c7191284010])) (.tip
    ([0x113318c192e84a9a229c71c12bc010]))) (.tip ([0x113318c192e68aa722bc71c1284010]))) (.fork (.tip
    ([0x113318c192e70a9a229c72f1284010])) (.tip ([0x113318c1a2ebca9c2284719129c010])))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x113318c1a2ebcaa722647211270010])) (.tip
    ([0x113318c1a2e64a9c228472f129c010]))) (.tip ([0x113318c192ebca9c2268721129c010]))) (.fork
    (.fork (.tip ([0x113318c192e68a9c229c72f1284010])) (.tip ([0x113318c212e68a99229c71c12bc010])))
    (.tip ([0x113318c192ebca9a2270721129c010])))) (.fork (.fork (.fork (.tip
    ([0x113318c192e9ca9a22bc71c1284010])) (.tip ([0x113318c1a2e64a9c229c72112bc010]))) (.tip
    ([0x113318c192ebcaa1229c71c1268010]))) (.fork (.fork (.tip ([0x113318c1a2ebca99229c71c1284010]))
    (.tip ([0x113318c1c2e68a99228472f129c010]))) (.tip ([0x113318c192ebca9a2270721129c010])))))
    (.fork (.fork (.fork (.fork (.tip ([0x113318c192e9ca9a22bc7211270010])) (.tip
    ([0x113318c192e68a9c22bc721129c010]))) (.tip ([0x113318c192e68aaf229c7211270010]))) (.fork
    (.fork (.tip ([0x113318c1a2e64a9c229c72f1284010])) (.tip ([0x113318c192e84a9a22bc71c129c010])))
    (.tip ([0x113318c192e68aaf228471c129c010])))) (.fork (.fork (.fork (.tip
    ([0x113318c192e68aaf22707271284010])) (.tip ([0x113318c1a2e84a9922bc71c129c010]))) (.tip
    ([0x113318c192e9caa122bc71c1268010]))) (.fork (.tip ([0x113318c192e70a9a22bc7271284010])) (.tip
    ([0x113318c2f2e68a9c229c7211264010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x113318c2f2e68aa7226471c1284010])) (.tip ([0x113318c212e68a9c22bc719129c010]))) (.tip
    ([0x113318c1a2ebca9c229c7211264010]))) (.fork (.fork (.tip ([0x113318c192ebca9c229c71a1284010]))
    (.tip ([0x113318c2f2e68a99228471c129c010]))) (.tip ([0x113318c1a2e64aaf2270721129c010]))))
    (.fork (.fork (.fork (.tip ([0x113318c1a2ebca9c22647271284010])) (.tip
    ([0x113318c1c2e68a99229c72112bc010]))) (.tip ([0x113318c1a2ebca99229c71c1284010]))) (.fork (.tip
    ([0x113318c1a2e64aaf229c7211270010])) (.tip ([0x113318c1a2e64a9c22bc721129c010]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x113318c1a2ebca99229c71c1284010])) (.tip
    ([0x113318c1a2e70a9922bc721129c010]))) (.tip ([0x113318c272e68a9c22bc7211264010]))) (.fork
    (.fork (.tip ([0x113318c192e68aa722bc71c1284010])) (.tip ([0x113318c1a2e70a9922bc721129c010])))
    (.tip ([0x113318c192e68a9c22bc721129c010])))) (.fork (.fork (.fork (.tip
    ([0x113318c1a2ebca9c229c7191284010])) (.tip ([0x113318c1a2e64aa1229c71c12bc010]))) (.tip
    ([0x113318c1a2e9ca9922bc71c1284010]))) (.fork (.tip ([0x113318c1a2e64a9c22bc7271284010])) (.tip
    ([0x113318c192ebca9c228471a129c010]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x113318c192ebcaa7226871c1284010])) (.tip ([0x113318c192e84a9c22bc71a129c010]))) (.tip
    ([0x113318c2f2e68a9c2264721129c010]))) (.fork (.fork (.tip ([0x113318c1a2e9ca9c22bc7191284010]))
    (.tip ([0x113318c1a2ebca99228471c129c010]))) (.tip ([0x113318c192e68aaf2270721129c010]))))
    (.fork (.fork (.fork (.tip ([0x113318c272e68a9922bc71c1284010])) (.tip
    ([0x113318c192e70a9a229c72112bc010]))) (.tip ([0x113318c2f2e68aa1229c71c1264010]))) (.fork (.tip
    ([0x113318c2f2e68a99229c71c1284010])) (.tip ([0x113318c192e68aaf2270721129c010]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x113318c272e68a9922bc7211270010])) (.tip
    ([0x113318c192e68a9c22bc721129c010]))) (.tip ([0x113318c192e9ca9c22bc7211268010]))) (.fork
    (.fork (.tip ([0x113318c1a2e64aa722bc7211270010])) (.tip ([0x113318c212e68a9922bc71c129c010])))
    (.tip ([0x113318c192ebca9c2268721129c010])))) (.fork (.fork (.fork (.tip
    ([0x113318c1a2e64aaf22707271284010])) (.tip ([0x113318c212e68a9922bc71c129c010]))) (.tip
    ([0x113318c272e68aa122bc71c1264010]))) (.fork (.tip ([0x113318c192e68a9c22bc7271284010])) (.tip
    ([0x113318c1a2e64a9c229c72112bc010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x113318c1a2ebca99229c7211270010])) (.tip ([0x113318c1a2e84a9c229c71912bc010]))) (.tip
    ([0x113318c192ebca9a229c7211270010]))) (.fork (.fork (.tip ([0x113318c192e68a9c229c72f1284010]))
    (.tip ([0x113318c1a2e64aa122bc71c129c010]))) (.tip ([0x113318c1a2ebca99228471c129c010]))))
    (.fork (.fork (.fork (.tip ([0x113318c192ebca9a22707271284010])) (.tip
    ([0x113318c1a2e64aa122bc71c129c010]))) (.tip ([0x113318c2f2e68a99229c71c1284010]))) (.fork (.tip
    ([0x113318c1a2e64a9c22bc7271284010])) (.tip ([0x113318c192ebca9c229c7211268010]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x113318c192e68aaf229c71c1284010])) (.tip
    ([0x113318c1c2e68a9922bc721129c010]))) (.tip ([0x113318c1a2ebcaa1226471c129c010]))) (.fork
    (.fork (.tip ([0x113318c192e68aa722bc71c1284010])) (.tip ([0x113318c192e70a9a228472f129c010])))
    (.tip ([0x113318c1a2e64a9c22bc721129c010])))) (.fork (.fork (.fork (.tip
    ([0x113318c192e68a9c229c72f1284010])) (.tip ([0x113318c1a2e84a99229c71c12bc010]))) (.tip
    ([0x113318c272e68a9922bc71c1284010]))) (.fork (.tip ([0x113318c1a2e70a99229c72f1284010])) (.tip
    ([0x113318c192e68a9c228472f129c010]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x463244c192ebcaa722687211270010])) (.tip ([0x463244c2f2e68a9c2284719129c010])))
    (.tip ([0x463244c1c2e68a99229c72f1284010]))) (.fork (.fork (.tip
    ([0x463244c1a2e64a9c229c72f1284010])) (.tip ([0x463244c192e68aa1229c71c12bc010]))) (.tip
    ([0x463244c1a2e64aa722bc71c1284010])))) (.fork (.fork (.fork (.tip
    ([0x463244c1a2e64aaf229c71c1284010])) (.tip ([0x463244c192e68a9c229c72112bc010]))) (.tip
    ([0x463244c2f2e68aa1226471c129c010]))) (.fork (.fork (.tip ([0x463244c192ebca9a229c71c1284010]))
    (.tip ([0x463244c1a2e70a99228472f129c010]))) (.tip ([0x463244c192e68a9c22bc721129c010])))))
    (.fork (.fork (.fork (.fork (.tip ([0x463244c2f2e68a99229c7211270010])) (.tip
    ([0x463244c212e68a9c229c71912bc010]))) (.tip ([0x463244c1a2ebca99229c7211270010]))) (.fork
    (.fork (.tip ([0x463244c2f2e68a9c229c7191284010])) (.tip ([0x463244c192e68aa122bc71c129c010])))
    (.tip ([0x463244c2f2e68a99228471c129c010])))) (.fork (.fork (.fork (.tip
    ([0x463244c1a2ebca9922707271284010])) (.tip ([0x463244c192e84a9a22bc71c129c010]))) (.tip
    ([0x463244c1a2e64aaf229c71c1284010]))) (.fork (.tip ([0x463244c192e68a9c22bc7271284010])) (.tip
    ([0x463244c1a2ebca9c229c7211264010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x463244c1a2ebcaa7226471c1284010])) (.tip ([0x463244c1a2e84a9c22bc719129c010]))) (.tip
    ([0x463244c192ebca9c229c7211268010]))) (.fork (.fork (.tip ([0x463244c272e68a9c22bc7191284010]))
    (.tip ([0x463244c192e68aaf228471c129c010]))) (.tip ([0x463244c2f2e68a992270721129c010]))))
    (.fork (.fork (.fork (.tip ([0x463244c192ebca9c22687271284010])) (.tip
    ([0x463244c1a2e70a99229c72112bc010]))) (.tip ([0x463244c192ebca9a229c71c1284010]))) (.fork (.tip
    ([0x463244c192e68aaf229c7211270010])) (.tip ([0x463244c2f2e68a992270721129c010]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x463244c192ebca9a229c71c1284010])) (.tip
    ([0x463244c192e70a9a22bc721129c010]))) (.tip ([0x463244c1a2e9ca9c22bc7211264010]))) (.fork
    (.fork (.tip ([0x463244c192e68aa722bc7211270010])) (.tip ([0x463244c192e70a9a22bc721129c010])))
    (.tip ([0x463244c1a2ebca9c2264721129c010])))) (.fork (.fork (.fork (.tip
    ([0x463244c192ebca9c229c71a1284010])) (.tip ([0x463244c192e68aa1229c71c12bc010]))) (.tip
    ([0x463244c192e9ca9a22bc71c1284010]))) (.fork (.tip ([0x463244c1c2e68a9922bc7271284010])) (.tip
    ([0x463244c192e68a9c229c72112bc010]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x463244c2f2e68aa722647211270010])) (.tip ([0x463244c192e68a9c228472f129c010]))) (.tip
    ([0x463244c1a2ebca9c2264721129c010]))) (.fork (.fork (.tip ([0x463244c192e9ca9c22bc71a1284010]))
    (.tip ([0x463244c192ebca9a228471c129c010]))) (.tip ([0x463244c1a2ebca992270721129c010]))))
    (.fork (.fork (.fork (.tip ([0x463244c1a2e9ca9922bc71c1284010])) (.tip
    ([0x463244c192e68a9c229c72112bc010]))) (.tip ([0x463244c1a2ebcaa1229c71c1264010]))) (.fork (.tip
    ([0x463244c192e68aaf229c71c1284010])) (.tip ([0x463244c1a2ebca992270721129c010]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x463244c1a2e9ca9922bc7211270010])) (.tip
    ([0x463244c1a2e64a9c22bc721129c010]))) (.tip ([0x463244c2f2e68a99229c7211270010]))) (.fork
    (.fork (.tip ([0x463244c192e68aa722bc7211270010])) (.tip ([0x463244c1a2e84a9922bc71c129c010])))
    (.tip ([0x463244c1a2e64aaf228471c129c010])))) (.fork (.fork (.fork (.tip
    ([0x463244c2f2e68a9922707271284010])) (.tip ([0x463244c192e68aa122bc71c129c010]))) (.tip
    ([0x463244c1a2e9caa122bc71c1264010]))) (.fork (.tip ([0x463244c1a2e70a9922bc7271284010])) (.tip
    ([0x463244c192e68a9c229c72112bc010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x463244c192ebca9a229c7211270010])) (.tip ([0x463244c192e84a9c229c71a12bc010]))) (.tip
    ([0x463244c2f2e68a9c229c7211264010]))) (.fork (.fork (.tip ([0x463244c1a2ebca9c229c7191284010]))
    (.tip ([0x463244c192e68aa122bc71c129c010]))) (.tip ([0x463244c192ebca9a228471c129c010]))))
    (.fork (.fork (.fork (.tip ([0x463244c2f2e68a9c22647271284010])) (.tip
    ([0x463244c192e68aa122bc71c129c010]))) (.tip ([0x463244c192e68aaf229c71c1284010]))) (.fork (.tip
    ([0x463244c192e68a9c22bc7271284010])) (.tip ([0x463244c192e68a9c22bc721129c010]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x463244c2f2e68a99229c71c1284010])) (.tip
    ([0x463244c192e68a9c22bc721129c010]))) (.tip ([0x463244c192ebcaa1226871c129c010]))) (.fork
    (.fork (.tip ([0x463244c1a2e64aa722bc71c1284010])) (.tip ([0x463244c1c2e68a9922bc721129c010])))
    (.tip ([0x463244c2f2e68a9c2264721129c010])))) (.fork (.fork (.fork (.tip
    ([0x463244c2f2e68a9c229c7191284010])) (.tip ([0x463244c192e84a9a229c71c12bc010]))) (.tip
    ([0x463244c192e68aa722bc71c1284010]))) (.fork (.tip ([0x463244c192e70a9a229c72f1284010])) (.tip
    ([0x463244c1a2ebca9c2284719129c010])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x463244c1a2ebcaa722647211270010])) (.tip ([0x463244c1a2e64a9c228472f129c010]))) (.tip
    ([0x463244c192ebca9c2268721129c010]))) (.fork (.fork (.tip ([0x463244c192e68a9c229c72f1284010]))
    (.tip ([0x463244c212e68a99229c71c12bc010]))) (.tip ([0x463244c192ebca9a2270721129c010]))))
    (.fork (.fork (.fork (.tip ([0x463244c192e9ca9a22bc71c1284010])) (.tip
    ([0x463244c1a2e64a9c229c72112bc010]))) (.tip ([0x463244c192ebcaa1229c71c1268010]))) (.fork
    (.fork (.tip ([0x463244c1a2ebca99229c71c1284010])) (.tip ([0x463244c1c2e68a99228472f129c010])))
    (.tip ([0x463244c192ebca9a2270721129c010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x463244c192e9ca9a22bc7211270010])) (.tip ([0x463244c192e68a9c22bc721129c010]))) (.tip
    ([0x463244c192e68aaf229c7211270010]))) (.fork (.fork (.tip ([0x463244c1a2e64a9c229c72f1284010]))
    (.tip ([0x463244c192e84a9a22bc71c129c010]))) (.tip ([0x463244c192e68aaf228471c129c010]))))
    (.fork (.fork (.fork (.tip ([0x463244c192e68aaf22707271284010])) (.tip
    ([0x463244c1a2e84a9922bc71c129c010]))) (.tip ([0x463244c192e9caa122bc71c1268010]))) (.fork (.tip
    ([0x463244c192e70a9a22bc7271284010])) (.tip ([0x463244c2f2e68a9c229c7211264010])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x463244c2f2e68aa7226471c1284010])) (.tip
    ([0x463244c212e68a9c22bc719129c010]))) (.tip ([0x463244c1a2ebca9c229c7211264010]))) (.fork
    (.fork (.tip ([0x463244c192ebca9c229c71a1284010])) (.tip ([0x463244c2f2e68a99228471c129c010])))
    (.tip ([0x463244c1a2e64aaf2270721129c010])))) (.fork (.fork (.fork (.tip
    ([0x463244c1a2ebca9c22647271284010])) (.tip ([0x463244c1c2e68a99229c72112bc010]))) (.tip
    ([0x463244c1a2ebca99229c71c1284010]))) (.fork (.tip ([0x463244c1a2e64aaf229c7211270010])) (.tip
    ([0x463244c1a2e64a9c22bc721129c010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x463244c1a2ebca99229c71c1284010])) (.tip ([0x463244c1a2e70a9922bc721129c010]))) (.tip
    ([0x463244c272e68a9c22bc7211264010]))) (.fork (.fork (.tip ([0x463244c192e68aa722bc71c1284010]))
    (.tip ([0x463244c1a2e70a9922bc721129c010]))) (.tip ([0x463244c192e68a9c22bc721129c010]))))
    (.fork (.fork (.fork (.tip ([0x463244c1a2ebca9c229c7191284010])) (.tip
    ([0x463244c1a2e64aa1229c71c12bc010]))) (.tip ([0x463244c1a2e9ca9922bc71c1284010]))) (.fork (.tip
    ([0x463244c1a2e64a9c22bc7271284010])) (.tip ([0x463244c192ebca9c228471a129c010]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x463244c192ebcaa7226871c1284010])) (.tip
    ([0x463244c192e84a9c22bc71a129c010]))) (.tip ([0x463244c2f2e68a9c2264721129c010]))) (.fork
    (.fork (.tip ([0x463244c1a2e9ca9c22bc7191284010])) (.tip ([0x463244c1a2ebca99228471c129c010])))
    (.tip ([0x463244c192e68aaf2270721129c010])))) (.fork (.fork (.fork (.tip
    ([0x463244c272e68a9922bc71c1284010])) (.tip ([0x463244c192e70a9a229c72112bc010]))) (.tip
    ([0x463244c2f2e68aa1229c71c1264010]))) (.fork (.tip ([0x463244c2f2e68a99229c71c1284010])) (.tip
    ([0x463244c192e68aaf2270721129c010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x463244c272e68a9922bc7211270010])) (.tip ([0x463244c192e68a9c22bc721129c010]))) (.tip
    ([0x463244c192e9ca9c22bc7211268010]))) (.fork (.fork (.tip ([0x463244c1a2e64aa722bc7211270010]))
    (.tip ([0x463244c212e68a9922bc71c129c010]))) (.tip ([0x463244c192ebca9c2268721129c010]))))
    (.fork (.fork (.fork (.tip ([0x463244c1a2e64aaf22707271284010])) (.tip
    ([0x463244c212e68a9922bc71c129c010]))) (.tip ([0x463244c272e68aa122bc71c1264010]))) (.fork (.tip
    ([0x463244c192e68a9c22bc7271284010])) (.tip ([0x463244c1a2e64a9c229c72112bc010])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x463244c1a2ebca99229c7211270010])) (.tip
    ([0x463244c1a2e84a9c229c71912bc010]))) (.tip ([0x463244c192ebca9a229c7211270010]))) (.fork
    (.fork (.tip ([0x463244c192e68a9c229c72f1284010])) (.tip ([0x463244c1a2e64aa122bc71c129c010])))
    (.tip ([0x463244c1a2ebca99228471c129c010])))) (.fork (.fork (.fork (.tip
    ([0x463244c192ebca9a22707271284010])) (.tip ([0x463244c1a2e64aa122bc71c129c010]))) (.tip
    ([0x463244c2f2e68a99229c71c1284010]))) (.fork (.tip ([0x463244c1a2e64a9c22bc7271284010])) (.tip
    ([0x463244c192ebca9c229c7211268010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x463244c192e68aaf229c71c1284010])) (.tip ([0x463244c1c2e68a9922bc721129c010]))) (.tip
    ([0x463244c1a2ebcaa1226471c129c010]))) (.fork (.fork (.tip ([0x463244c192e68aa722bc71c1284010]))
    (.tip ([0x463244c192e70a9a228472f129c010]))) (.tip ([0x463244c1a2e64a9c22bc721129c010]))))
    (.fork (.fork (.fork (.tip ([0x463244c192e68a9c229c72f1284010])) (.tip
    ([0x463244c1a2e84a99229c71c12bc010]))) (.tip ([0x463244c272e68a9922bc71c1284010]))) (.fork (.tip
    ([0x463244c1a2e70a99229c72f1284010])) (.tip ([0x463244c192e68a9c228472f129c010])))))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x46309cbaf2a68721127000c])) (.tip ([0x463068baf2a70721129c00c]))) (.fork (.tip
    ([0x463068baf2a9c71c128400c])) (.tip ([0x463070b9a2a9c72112bc00c])))) (.fork (.fork (.tip
    ([0x1c3068baf2a9c746128400c])) (.tip ([0x1c30bcb9a2a9c721131800c]))) (.tip
    ([0x463068ba72abc721127000c])))) (.fork (.fork (.fork (.tip ([0x2f3068bc62a9c71c128400c])) (.tip
    ([0x4630bcb9a2a70721129c00c]))) (.fork (.tip ([0x1a3118b9c2a9c72f128400c])) (.tip
    ([0x463068ba12a9c71c12bc00c])))) (.fork (.fork (.tip ([0x463068baf2a9c71c128400c])) (.tip
    ([0x463070ba12abc71a129c00c]))) (.tip ([0x463068baf2a9c71c128400c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x463068baf2a9c721127000c])) (.tip ([0x463068baf2a8471c129c00c]))) (.fork (.tip
    ([0x463068b9c2abc727128400c])) (.tip ([0x213068bc62abc71c129c00c])))) (.fork (.fork (.tip
    ([0x463070ba72abc71a128400c])) (.tip ([0x1c3118baf2a8471a129c00c]))) (.tip
    ([0x463084baf2a9c71c126800c])))) (.fork (.fork (.fork (.tip ([0x1a3118baf2a70727128400c])) (.tip
    ([0x1c3068bc62abc721129c00c]))) (.fork (.tip ([0x1c3068baf2a9c721131800c])) (.tip
    ([0x463084b9a2abc71c129c00c])))) (.fork (.fork (.tip ([0x46309cb9a2abc721127000c])) (.tip
    ([0x463070b9a2abc721129c00c]))) (.tip ([0x463068ba72abc71c128400c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x46309cbaf2a6871c128400c])) (.tip ([0x463068baf2a8471c129c00c]))) (.fork
    (.tip ([0x2f3118b9a2a9c721127000c])) (.tip ([0x463068b9c2a9c72112bc00c])))) (.fork (.fork (.tip
    ([0x1c3118b9a2a9c72f128400c])) (.tip ([0x1c3068bc62a9c72112bc00c]))) (.tip
    ([0x463084baf2a6871c129c00c])))) (.fork (.fork (.fork (.tip ([0x1c3118baf2a68727128400c])) (.tip
    ([0x1c3118b9a2abc721129c00c]))) (.fork (.tip ([0x1c30bcb9a2b18721129c00c])) (.tip
    ([0x213118b9a2a9c71c12bc00c])))) (.fork (.fork (.tip ([0x4630bcb9a2a9c71c128400c])) (.tip
    ([0x463070ba12a9c71a12bc00c]))) (.tip ([0x213068ba72abc71c131800c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x463068baf2a9c71c128400c])) (.tip ([0x463068baf2a70721129c00c]))) (.fork (.tip
    ([0x463070b9a2abc727128400c])) (.tip ([0x213118b9a2abc71c129c00c])))) (.fork (.fork (.tip
    ([0x46309cb9a2abc71c128400c])) (.tip ([0x1c30bcb9a2a84746129c00c]))) (.tip
    ([0x463068baf2a9c71c128400c])))) (.fork (.fork (.fork (.tip ([0x2f3068bc62a70727128400c])) (.tip
    ([0x1c3118baf2a9c721126800c]))) (.fork (.tip ([0x1a3118baf2a9c721127000c])) (.tip
    ([0x213118b9a2abc71c129c00c])))) (.fork (.fork (.tip ([0x46309cb9a2abc71c128400c])) (.tip
    ([0x1c3118b9a2abc721129c00c]))) (.tip ([0x463068baf2a70721129c00c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x273068baf2b18721127000c])) (.tip ([0x463068baf2a8471c129c00c])))
    (.fork (.tip ([0x2f3118b9a2a9c71c128400c])) (.tip ([0x1c3068bc62a9c72112bc00c])))) (.fork (.fork
    (.tip ([0x1c30bcb9a2a9c746128400c])) (.tip ([0x1c3118b9a2a9c72112bc00c]))) (.tip
    ([0x46309cb9a2abc721127000c])))) (.fork (.fork (.fork (.tip ([0x1a3118ba72abc71c128400c])) (.tip
    ([0x463068b9c2abc721129c00c]))) (.fork (.tip ([0x1c3118baf2a68721129c00c])) (.tip
    ([0x1a3118ba12a9c71c12bc00c])))) (.fork (.fork (.tip ([0x463070b9a2a9c72f128400c])) (.tip
    ([0x1c3068ba12abc746129c00c]))) (.tip ([0x463084ba72abc71c126800c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x463068ba72abc721127000c])) (.tip ([0x463070baf2a68721129c00c]))) (.fork (.tip
    ([0x1c3118b9a2abc727128400c])) (.tip ([0x1a3118ba12abc71c129c00c])))) (.fork (.fork (.tip
    ([0x463068ba72abc71c128400c])) (.tip ([0x463070b9a2a8472f129c00c]))) (.tip
    ([0x213068baf2a9c71c131800c])))) (.fork (.fork (.fork (.tip ([0x2f3118b9a2a70727128400c])) (.tip
    ([0x1c3118b9a2abc721129c00c]))) (.fork (.tip ([0x1c30bcb9a2a9c721131800c])) (.tip
    ([0x463068ba12abc71c129c00c])))) (.fork (.fork (.tip ([0x273068bc62abc721127000c])) (.tip
    ([0x463068b9c2abc721129c00c]))) (.tip ([0x273118b9a2abc71c128400c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x273068baf2b1871c128400c])) (.tip ([0x4630bcb9a2a8471c129c00c]))) (.fork
    (.tip ([0x463070b9a2abc727128400c])) (.tip ([0x463084b9a2abc71c129c00c])))) (.fork (.fork (.tip
    ([0x1c3068bc62a9c72f128400c])) (.tip ([0x1c3118b9a2a9c72112bc00c]))) (.tip
    ([0x213068baf2b1871c129c00c])))) (.fork (.fork (.fork (.tip ([0x1c30bcb9a2b18727128400c])) (.tip
    ([0x2f3118b9a2a70721129c00c]))) (.fork (.tip ([0x1c3118baf2a9c721126800c])) (.tip
    ([0x1a3118baf2a8471c129c00c])))) (.fork (.fork (.tip ([0x463068b9c2a9c72f128400c])) (.tip
    ([0x1c3068ba12a9c74612bc00c]))) (.tip ([0x463068ba72abc71c128400c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4630bcb9a2a9c71c128400c])) (.tip ([0x463070b9a2abc721129c00c]))) (.fork (.tip
    ([0x463068b9c2abc727128400c])) (.tip ([0x463084b9a2a9c71c12bc00c])))) (.fork (.fork (.tip
    ([0x463070baf2a9c71a128400c])) (.tip ([0x1c3068bc62a8472f129c00c]))) (.tip
    ([0x4630bcb9a2a9c71c128400c])))) (.fork (.fork (.fork (.tip ([0x1c3118baf2a9c71a128400c])) (.tip
    ([0x1c3068baf2a9c721131800c]))) (.fork (.tip ([0x463070ba72abc721126800c])) (.tip
    ([0x1a3118b9c2abc721129c00c])))) (.fork (.fork (.tip ([0x273068bc62abc71c128400c])) (.tip
    ([0x463070b9a2abc721129c00c]))) (.tip ([0x4630bcb9a2a70721129c00c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x273118baf2a68721127000c])) (.tip
    ([0x2f3068bc62a70721129c00c]))) (.fork (.tip ([0x1a3118baf2a9c71c128400c])) (.tip
    ([0x1c3118b9a2a9c72112bc00c])))) (.fork (.fork (.tip ([0x4630bcb9a2a9c71c128400c])) (.tip
    ([0x463070b9a2a9c72112bc00c]))) (.tip ([0x1c3068ba72abc721131800c])))) (.fork (.fork (.fork
    (.tip ([0x463068ba72abc71c128400c])) (.tip ([0x1c30bcb9a2b18721129c00c]))) (.fork (.tip
    ([0x463070baf2a68721129c00c])) (.tip ([0x213068bc62a9c71c12bc00c])))) (.fork (.fork (.tip
    ([0x1c3068baf2a9c746128400c])) (.tip ([0x1c3118ba12abc71a129c00c]))) (.tip
    ([0x2f3068bc62a9c71c128400c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1a3118baf2a9c721127000c])) (.tip ([0x2f3068bc62a8471c129c00c]))) (.fork (.tip
    ([0x1c3068bc62abc727128400c])) (.tip ([0x463068ba12abc71c129c00c])))) (.fork (.fork (.tip
    ([0x1c3118ba72abc71a128400c])) (.tip ([0x1c3068baf2a84746129c00c]))) (.tip
    ([0x213118baf2a9c71c126800c])))) (.fork (.fork (.fork (.tip ([0x4630bcb9a2a70727128400c])) (.tip
    ([0x463070b9a2abc721129c00c]))) (.fork (.tip ([0x4630bcb9a2a9c721127000c])) (.tip
    ([0x213118b9a2abc71c129c00c])))) (.fork (.fork (.tip ([0x273118b9a2abc721127000c])) (.tip
    ([0x1c3118b9a2abc721129c00c]))) (.tip ([0x46309cb9a2abc71c128400c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x273118baf2a6871c128400c])) (.tip ([0x4630bcb9a2a8471c129c00c]))) (.fork
    (.tip ([0x2f3068bc62a9c721127000c])) (.tip ([0x1a3118b9c2a9c72112bc00c])))) (.fork (.fork (.tip
    ([0x463068b9c2a9c72f128400c])) (.tip ([0x463070b9a2a9c72112bc00c]))) (.tip
    ([0x213118baf2a6871c129c00c])))) (.fork (.fork (.fork (.tip ([0x1c3068baf2b18727128400c])) (.tip
    ([0x1a3118baf2a70721129c00c]))) (.fork (.tip ([0x463070baf2a9c721126800c])) (.tip
    ([0x463084b9a2a9c71c12bc00c])))) (.fork (.fork (.tip ([0x1c30bcb9a2a9c746128400c])) (.tip
    ([0x1c3118ba12a9c71a12bc00c]))) (.tip ([0x21309cb9a2abc71c131800c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x1a3118baf2a9c71c128400c])) (.tip ([0x1c3068baf2b18721129c00c]))) (.fork (.tip
    ([0x1c3118b9a2abc727128400c])) (.tip ([0x463084b9a2abc71c129c00c])))) (.fork (.fork (.tip
    ([0x1c309cb9a2abc746128400c])) (.tip ([0x463068b9c2a8472f129c00c]))) (.tip
    ([0x1a3118baf2a9c71c128400c])))) (.fork (.fork (.fork (.tip ([0x463070baf2a9c71a128400c])) (.tip
    ([0x463068baf2a9c721127000c]))) (.fork (.tip ([0x2f3118b9a2a9c721127000c])) (.tip
    ([0x1a3118ba12abc71c129c00c])))) (.fork (.fork (.tip ([0x273118b9a2abc71c128400c])) (.tip
    ([0x1a3118b9c2abc721129c00c]))) (.tip ([0x1a3118baf2a70721129c00c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x2730bcb9a2b18721127000c])) (.tip ([0x1a3118baf2a8471c129c00c])))
    (.fork (.tip ([0x4630bcb9a2a9c721127000c])) (.tip ([0x1c3118b9a2a9c72112bc00c])))) (.fork (.fork
    (.tip ([0x463070b9a2a9c72f128400c])) (.tip ([0x463068b9c2a9c72112bc00c]))) (.tip
    ([0x1c309cb9a2abc721131800c])))) (.fork (.fork (.fork (.tip ([0x463070baf2a68727128400c])) (.tip
    ([0x1c3068bc62abc721129c00c]))) (.fork (.tip ([0x1c3068baf2b18721129c00c])) (.tip
    ([0x463068ba12a9c71c12bc00c])))) (.fork (.fork (.tip ([0x1c3118b9a2a9c72f128400c])) (.tip
    ([0x1c3084b9a2abc746129c00c]))) (.tip ([0x213118ba72abc71c126800c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x1a3118ba72abc721127000c])) (.tip ([0x1c3118baf2a68721129c00c]))) (.fork (.tip
    ([0x1a3118b9c2abc727128400c])) (.tip ([0x463068ba12abc71c129c00c])))) (.fork (.fork (.tip
    ([0x1c3068ba72abc746128400c])) (.tip ([0x1c3118b9a2a8472f129c00c]))) (.tip
    ([0x2130bcb9a2a9c71c131800c])))) (.fork (.fork (.fork (.tip ([0x463068baf2a70727128400c])) (.tip
    ([0x463070baf2a9c721126800c]))) (.fork (.tip ([0x463068baf2a9c721127000c])) (.tip
    ([0x213068bc62abc71c129c00c])))) (.fork (.fork (.tip ([0x273118b9a2abc721127000c])) (.tip
    ([0x1c3068bc62abc721129c00c]))) (.tip ([0x273068bc62abc71c128400c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x2730bcb9a2b1871c128400c])) (.tip ([0x2f3118b9a2a8471c129c00c]))) (.fork
    (.tip ([0x1c3118b9a2abc727128400c])) (.tip ([0x213118b9a2abc71c129c00c])))) (.fork (.fork (.tip
    ([0x1c3118b9a2a9c72f128400c])) (.tip ([0x463070baf2a8471a129c00c]))) (.tip
    ([0x2130bcb9a2b1871c129c00c])))) (.fork (.fork (.fork (.tip ([0x463068baf2a70727128400c])) (.tip
    ([0x463068b9c2abc721129c00c]))) (.fork (.tip ([0x463068baf2a9c721127000c])) (.tip
    ([0x2f3118b9a2a8471c129c00c])))) (.fork (.fork (.tip ([0x1c3068bc62a9c72f128400c])) (.tip
    ([0x1c3084b9a2a9c74612bc00c]))) (.tip ([0x1a3118ba72abc71c128400c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2f3118b9a2a9c71c128400c])) (.tip ([0x1c3118b9a2abc721129c00c]))) (.fork (.tip
    ([0x1c3068bc62abc727128400c])) (.tip ([0x213118b9a2a9c71c12bc00c])))) (.fork (.fork (.tip
    ([0x1c3118baf2a9c71a128400c])) (.tip ([0x1c3118b9a2a8472f129c00c]))) (.tip
    ([0x2f3118b9a2a9c71c128400c])))) (.fork (.fork (.fork (.tip ([0x463068baf2a9c71c128400c])) (.tip
    ([0x4630bcb9a2a9c721127000c]))) (.fork (.tip ([0x1c3118ba72abc721126800c])) (.tip
    ([0x1a3118b9c2a8472f129c00c])))) (.fork (.fork (.tip ([0x273118b9a2abc71c128400c])) (.tip
    ([0x1c3118b9a2abc721129c00c]))) (.tip ([0x2f3118b9a2a70721129c00c]))))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x463084b9a2abc71c129c00c])) (.tip ([0x463068ba12a9c71c12bc00c]))) (.tip
    ([0x463068ba12abc71c129c00c]))) (.fork (.fork (.tip ([0x4630bcb9a2a8471c129c00c])) (.tip
    ([0x463068baf2a70721129c00c]))) (.tip ([0x463068b9c2a9c72112bc00c])))) (.fork (.fork (.fork
    (.tip ([0x4630bcb9a2a9c721127000c])) (.tip ([0x4630bcb9a2a9c71c128400c]))) (.tip
    ([0x463068ba72abc71c128400c]))) (.fork (.tip ([0x463068baf2a9c721127000c])) (.tip
    ([0x463068baf2a8471c129c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x463068b9c2a8472f129c00c])) (.tip ([0x4630bcb9a2a9c71c128400c]))) (.tip
    ([0x463070b9a2a9c72f128400c]))) (.fork (.fork (.tip ([0x463068ba72abc71c128400c])) (.tip
    ([0x463068ba12abc71c129c00c]))) (.tip ([0x463068baf2a9c721127000c])))) (.fork (.fork (.fork
    (.tip ([0x463068ba72abc721127000c])) (.tip ([0x463068b9c2abc727128400c]))) (.tip
    ([0x4630bcb9a2a8471c129c00c]))) (.fork (.tip ([0x4630bcb9a2a70721129c00c])) (.tip
    ([0x4630bcb9a2a9c71c128400c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x463068baf2a9c721127000c])) (.tip ([0x463068b9c2abc721129c00c]))) (.tip
    ([0x463068ba72abc721127000c]))) (.fork (.fork (.tip ([0x4630bcb9a2a9c71c128400c])) (.tip
    ([0x463070b9a2abc721129c00c]))) (.tip ([0x463068b9c2abc721129c00c])))) (.fork (.fork (.fork
    (.tip ([0x463084b9a2a9c71c12bc00c])) (.tip ([0x463068baf2a70727128400c]))) (.tip
    ([0x463070b9a2a9c72112bc00c]))) (.fork (.tip ([0x463068ba72abc71c128400c])) (.tip
    ([0x4630bcb9a2a70721129c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x463070b9a2a8472f129c00c])) (.tip ([0x463070b9a2abc721129c00c]))) (.tip
    ([0x4630bcb9a2a9c721127000c]))) (.fork (.fork (.tip ([0x46309cb9a2abc721127000c])) (.tip
    ([0x463068baf2a9c71c128400c]))) (.tip ([0x4630bcb9a2a9c721127000c])))) (.fork (.fork (.fork
    (.tip ([0x463068b9c2a8472f129c00c])) (.tip ([0x463068baf2a9c71c128400c]))) (.tip
    ([0x4630bcb9a2a9c71c128400c]))) (.fork (.tip ([0x46309cb9a2abc71c128400c])) (.tip
    ([0x4630bcb9a2a8471c129c00c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x463070b9a2a8472f129c00c])) (.tip ([0x463068baf2a8471c129c00c]))) (.tip
    ([0x4630bcb9a2a9c721127000c]))) (.fork (.fork (.tip ([0x463070b9a2abc721129c00c])) (.tip
    ([0x463068b9c2abc721129c00c]))) (.tip ([0x463068baf2a8471c129c00c])))) (.fork (.fork (.fork
    (.tip ([0x46309cb9a2abc721127000c])) (.tip ([0x463068ba72abc71c128400c]))) (.tip
    ([0x463070b9a2abc721129c00c]))) (.fork (.tip ([0x463068baf2a70727128400c])) (.tip
    ([0x463068baf2a70721129c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x46309cb9a2abc71c128400c])) (.tip ([0x463068baf2a70721129c00c]))) (.tip
    ([0x463068b9c2a9c72f128400c]))) (.fork (.fork (.tip ([0x463068ba12a9c71c12bc00c])) (.tip
    ([0x463068baf2a9c71c128400c]))) (.tip ([0x463068b9c2abc727128400c])))) (.fork (.fork (.fork
    (.tip ([0x463084b9a2abc71c129c00c])) (.tip ([0x463068baf2a9c721127000c]))) (.tip
    ([0x463070b9a2abc727128400c]))) (.fork (.tip ([0x463068baf2a8471c129c00c])) (.tip
    ([0x4630bcb9a2a9c71c128400c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x463070b9a2a9c72f128400c])) (.tip ([0x463068baf2a9c71c128400c]))) (.tip
    ([0x4630bcb9a2a70727128400c]))) (.fork (.fork (.tip ([0x46309cb9a2abc71c128400c])) (.tip
    ([0x463084b9a2abc71c129c00c]))) (.tip ([0x4630bcb9a2a70727128400c])))) (.fork (.fork (.fork
    (.tip ([0x463068baf2a9c71c128400c])) (.tip ([0x463070b9a2abc727128400c]))) (.tip
    ([0x463084b9a2a9c71c12bc00c]))) (.fork (.tip ([0x463068b9c2a9c72f128400c])) (.tip
    ([0x46309cb9a2abc71c128400c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x463068ba12abc71c129c00c])) (.tip ([0x463084b9a2abc71c129c00c]))) (.tip
    ([0x4630bcb9a2a8471c129c00c]))) (.fork (.fork (.tip ([0x4630bcb9a2a70721129c00c])) (.tip
    ([0x463068ba12abc71c129c00c]))) (.tip ([0x463068baf2a9c71c128400c])))) (.fork (.fork (.fork
    (.tip ([0x463068baf2a70721129c00c])) (.tip ([0x4630bcb9a2a70721129c00c]))) (.tip
    ([0x463068b9c2abc721129c00c]))) (.fork (.tip ([0x463070b9a2a9c72112bc00c])) (.tip
    ([0x463068b9c2a9c72112bc00c])))))))) i)

/-- The stage with 13 crossings scanned. -/
noncomputable def stage13 : Stage :=
  readStage 13 224 1 [17, 25, 20, 22, 19, 3, 18, 5, 16, 12, 15, 10, 13, 6, 11,
  4, 8, 1, 2, 7] [(1, 7), (2, 6), (7, 5), (4, 8), (8, 0), (6, 10), (11, 3), (10, 12), (13, 5), (12,
  14), (15, 3), (5, 17), (16, 14), (3, 19), (18, 14), (19, 21), (20, 22), (22, 14), (17, 25), (25,
  23)] (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [] 0 128
  [0x20812e00101014404102547020201c008204b8e0404008010408900080800802081305c1010004005])) (.tip
  (readGen [0xe2e5c004] 4 132
  [0x2081305c101025403f025470202049008204709040408801040982a080810201f811200101006c005]))) (.fork
  (.tip (readGen [0x171c24004] 4 132
  [0x1002081305c1010104041025c48202017007e04a890404025010408e12080803601f8130541010040007,
  0x8204a8004040d000fc08e0008081])) (.tip (readGen [0x5c70e2a54006] 3 131
  [0x8201f811c0010102f804102540020204d807e04700040408e01040970008080b201f811200101008c008,
  0x41025c48202067007e04b9504040c400fc0982e08081])))) (.fork (.fork (.tip (readGen
  [0x5c7181224006] 5 133
  [0x52020811200101027803f026048202038007e04a8e040402b00fc09512080804c01f812e541010088006,
  0x10408e0008081])) (.tip (readGen [0x54b971c60006] 7 135
  [0xfc09700080814c01f81120010100d4002]))) (.tip (readGen [0x172a54704] 4 132
  [0x20812a38101027404102540020204b807e04b95040406201040980008080c202081120010100a8005])))) (.fork
  (.fork (.fork (.tip (readGen [0x60a971c24006] 5 133
  [0xa2020811c001010224041025ca8202021008204c150404030010409812080804c01f811c241010070006,
  0xfc0980008081])) (.tip (readGen [0x38a952e5c006] 5 133
  [0x1f811c00101027c03f025c7020204c808204c17040409600fc0981c0808122020811c241010214005]))) (.fork
  (.tip (readGen [0x182e5c7151224008] 6 134
  [0x3f02380020206f807e04c17040403600fc0982a080806601f813054101009c004])) (.tip (readGen
  [0x5c7092a54006] 5 133
  [0xb401f81305c101034803f0260a8202068807e04b8904040b400fc09512080814601f812a0010101c0006,
  0x10408e0008081])))) (.fork (.fork (.tip (readGen [0x171c24004] 6 134
  [0x41025400202069807e04a89040403600fc0972a080806802081302410100c4004])) (.tip (readGen
  [0x5470e125c006] 5 133
  [0x20812e24101036803f025c48202065807e0470004040b400fc0982e0808162020812a241010264005]))) (.tip
  (readGen [0x171c24004] 6 134 [0x7e04a8e040407801040982a08080e201f812a2410100d8003])))))
  (.fork (.fork (.fork (.fork (.tip (readGen [0x5c702] 1 129
  [0xaa020812e54101010c03f022400202006007e04a8e040400a00fc0982e080801201f8130381010008007,
  0x8204700040407c01040970008080])) (.tip (readGen [0x2470e2e5c006] 5 133
  [0x20812a38101036803f0260b820206b007e04a8904040ad00fc0982a080811201f811c0010101c0005]))) (.fork
  (.tip (readGen [0x151c38b971224008] 4 132
  [0x9802081305c101012c0410260a8202024807e04a89040402a00fc08e12080804a020812a38101006c009,
  0x1f811200101025c03f022400202049007e04a89040407601040972a08080])) (.tip (readGen
  [0x24c182a5470e2e5c00a] 5 133
  [0x9801f813054101032c03f02604820204c007e04c09040409301040981c080811201f812a0010101d0007,
  0x7e0470004040d100fc0972a08081])))) (.fork (.fork (.tip (readGen [0x172a5470e1224008] 4 132
  [0x60020812e2410101d803f025448202026008204a8e040402e010409712080805402081305c10100a4006,
  0x1040950008081])) (.tip (readGen [0x384982e5c006] 5 133
  [0x1f8130241010358041025470202058808204a8904040ab0104097120808152020811c0010100bc005]))) (.tip
  (readGen [0x24b971c38006] 3 131
  [0x1f812a001010338041025c4820204d807e04a8e040407200fc0970008080d801f81305c10101a4005])))) (.fork
  (.fork (.fork (.tip (readGen [0xe3060b971224008] 4 132
  [0x2a01f811c2410101b4041025470202025807e04709040404100fc0982e080803601f8130541010068006,
  0xfc0890008081])) (.tip (readGen [0x182a5470e2e5c008] 6 134
  [0x1f813024101036c03f02544820205900820470004040a401040972a0808134020811200101013c005]))) (.fork
  (.tip (readGen [0x171c60004] 4 132
  [0x3a020811c00101023403f026048202035008204a8e040406101040972a08080b40208112001010080007,
  0x7e04a8004040c200fc0980008081])) (.tip (readGen [0x547092e5c006] 5 133
  [0x7e04b9504040da00fc0982e08081b201f812e0010101e4003])))) (.fork (.fork (.tip (readGen
  [0x54702] 1 129
  [0x20812e0010102e003f025c70202021807e04480040403c00fc0982e0808072020812e541010028005])) (.tip
  (readGen [0x151c5c004] 2 130
  [0x80020812e5410102e80410260b820205c807e04b8e040407e00fc0950008080bc01f8112001010118007,
  0x8204b8904040c6010408e0008081]))) (.tip (readGen [0x5ca951c24006] 7 135
  [0x1f81305410101ec001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x24002] 1
  129 [0x20812e00101019004102547020201e008204b89040401301040971c080801801f81305c1010014005]))
  (.tip (readGen [0x2470e2e5c006] 5 133
  [0x9601f81302410102a403f0260a8202044807e04b95040408500fc08e0008080e0020811c0010100c0006,
  0x1040951c08081]))) (.fork (.tip (readGen [0x54c182e5c706] 3 131
  [0xfe01f813054101017003f0260b820202c808204b95040404500fc0981c0808076020811200101003c007,
  0x8204c0004040c100fc08e0008080])) (.tip (readGen [0x171c54004] 4 132
  [0x8a020813054101030803f025ca8202050808204a80040409d00fc08e00080812401f8112001010094007,
  0x8204a8904040d001040982e08081])))) (.fork (.fork (.tip (readGen [0x60b971c38a95122400a] 5
  133 [0x9a01f811c24101012803f026048202021007e04a89040402f01040972a080804c020812e24101008800a,
  0x10408e00080815601f811200101028803f026048202037808204c150404050010408e1208080])) (.tip
  (readGen [0x5c7182a54006] 7 135 [0x7e04a8904040b600fc0972a080814c02081120010100dc003])))
  (.tip (readGen [0x92e5c004] 2 130
  [0x1f812a381010318041025c48202045007e04b8e0404082010408e0008080d002081305c1010194005])))) (.fork
  (.fork (.fork (.tip (readGen [0x60b971224006] 3 131
  [0x1f811200101022c041025470202023807e04709040401e01040981c0808030020812e381010054005])) (.tip
  (readGen [0x547182e5c006] 7 135 [0x1040981208081b801f811c2410102bc002]))) (.fork (.tip
  (readGen [0x181c38a952e5c008] 4 132
  [0x1f812e3810102f003f026070202048007e04c09040406700fc08e0008080b401f8112001010058005])) (.tip
  (readGen [0x24c182e5c70e2a5400a] 7 135
  [0x820470004040dc01040982e08081aa01f8130241010298003])))) (.fork (.fork (.tip (readGen
  [0x54b971c24006] 7 135 [0xfc0970008081aa01f81302410100d4002])) (.tip (readGen
  [0x171c384892a54008] 6 134 [0x8204b8904040d301040982e080816a020812a241010294003]))) (.tip
  (readGen [0x172a547093060008] 6 134
  [0x7e04a8004040db01040980008080f0020812e5410101d4003]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x171c24004] 2 130
  [0x3a01f811c24101005c041025470202008808204b95040400e01040982e080801a01f8130381010018008,
  0x41023800202041007e04b80040406801040971208080])) (.tip (readGen [0xe2e5c004] 4 132
  [0x2a01f812a38101024803f025ca8202048008204c0e040408d010408e12080811001f811c241010210008,
  0x3f02380020204e807e04a8e040409701040982e08081]))) (.fork (.tip (readGen [0x547171224006] 5
  133 [0xf201f812e54101013803f0260b8202026808204c17040404a00fc08e120808064020812e2410100b0007,
  0x8204480040409900fc0971208080])) (.tip (readGen [0x151c24c182e5c008] 6 134
  [0xae01f811c00101035003f0260b8202066807e04c09040409a00fc09812080812801f812e0010101d4006,
  0x1040981c08081])))) (.fork (.fork (.tip (readGen [0x151c24004] 6 134
  [0x3f025c00202066807e04c00040407501040971c080806802081302410100b4004])) (.tip (readGen
  [0x604891c38a952e5c00a] 7 135 [0x8204b8e04040b3010409712080815e020811c0010100d4003]))) (.tip
  (readGen [0x171c24004] 4 132
  [0x3a01f812a3810101d8041025ca8202037008204c17040406d01040980008080d401f812e2410100b8007,
  0x7e04a8004040d001040890008081])))) (.fork (.fork (.fork (.tip (readGen [0x182a38b971224008]
  6 134 [0xfc08e1208080e2020813038101013c002])) (.tip (readGen [0x60b971c38006] 5 133
  [0x7e04a8004040a2010409700080813c01f81120010100bc003]))) (.fork (.tip (readGen [0x182e5c704]
  4 132 [0x8a02081305c101027404102600020204e008204700040409500fc0982a08080ba0208112001010104006,
  0xfc0950008081])) (.tip (readGen [0x151c24c182e5c008] 8 136 [])))) (.fork (.fork (.tip
  (readGen [0x151c24004] 2 130
  [0x20812e00101031803f025c48202023008204c17040403d00fc0972a080802201f812e381010038005])) (.tip
  (readGen [0x547182e5c006] 5 133
  [0x98020811c00101030c0410260b820204c807e04c0e040409600fc0970008080c601f8112001010128006,
  0x1040981208081]))) (.tip (readGen [0xe2e5c004] 2 130
  [0xfc02081305c10101f403f02380020202d807e04700040405701040981c08080a601f811200101005c009,
  0x1f812a3810102e803f025c70202045008204709040408201040972a08080]))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readGen [0x173060704] 2 130
  [0x1f813038101015c041026000202029808204a8e040403a010408900080800c020812e54101000c005])) (.tip
  (readGen [0x2470e2e5c006] 3 131
  [0x4e01f811c24101023003f025ca8202043007e04c17040408300fc08e0008080d80208130381010198007,
  0x8204a8e04040c900fc0971208081]))) (.fork (.tip (readGen [0x153060b971c24008] 6 134
  [0x3f02380020206b808204c0004040d401040982e080806801f813024101009c004])) (.tip (readGen
  [0x5c7182a54006] 5 133
  [0xa201f812e54101030c0410260a8202051808204a80040409e00fc08e00080812601f8112001010098006,
  0x1040981208081])))) (.fork (.fork (.tip (readGen [0x152e5c7181224008] 6 134
  [0x4102380020205600820448004040a000fc0971c080805a01f812e24101009c004])) (.tip (readGen
  [0x182e5c70e2a54008] 6 134
  [0x3f02544820205a807e04b9504040a4010409700080814002081120010100cc004]))) (.tip (readGen
  [0x54702] 5 133 [0x41025c7020204f808204b80040409900fc0980008080c602081120010100b0004]))))
  (.fork (.fork (.fork (.tip (readGen [0x182e5ca951c24008] 4 132
  [0xe6020812a24101012c03f025470202020808204c15040403f01040982e080805402081302410100a4007,
  0x7e04a8004040ca00fc0980008080])) (.tip (readGen [0x5470e2e5c006] 5 133
  [0x1f81305c101037804102544820206d007e0470904040ad00fc0982a080812601f8112001010138005]))) (.fork
  (.tip (readGen [0x182e5c004] 2 130
  [0x7201f81303810101f403f026048202032807e04700040405600fc0971c08080a601f8112001010050006,
  0xfc0951c08081])) (.tip (readGen [0x182e5c7092a54008] 6 134
  [0x4102380020206e807e04c1504040d400fc0982e08081a601f81302410102d4004])))) (.fork (.fork (.tip
  (readGen [0x171c38a951224008] 6 134
  [0x41022400202052808204b950404036010409712080806802081305c10100cc004])) (.tip (readGen
  [0x604892a5470e2e5c00a] 7 135 [0xfc08e00080816c01f812e5410102cc002]))) (.tip (readGen
  [0x92e5ca951c38008] 4 132 [0x7e04a8004040d801040970008080ec02081305c10101cc003]))))) (.fork
  (.fork (.fork (.fork (.tip (readGen [0x172a54704] 2 130
  [0x74020812e00101017803f02547020202d807e04c15040403a00fc08900080802202081305c101002c006,
  0xfc0950008081])) (.tip (readGen [0x5c002] 3 131
  [0x1f811c24101029c03f02380020204d807e04a8e040408e00fc0971c080811801f81305c101022c005]))) (.fork
  (.tip (readGen [0x151c60b971224008] 6 134
  [0x3f02240020204d007e04480040409400fc09712080805a01f811c24101009c004])) (.tip (readGen
  [0x24a951c38c182e5c00a] 5 133
  [0xac01f811c0010103480410260a8202066008204c1704040cb010409812080816201f812a0010101dc008,
  0x3f02544820206f008204c1504040d901040951c08081])))) (.fork (.fork (.tip (readGen
  [0x5ca951c24006] 5 133
  [0x9602081300010101d003f025448202027008204a8e040403001040972a080805801f81302410100ac006,
  0x1040950008081])) (.tip (readGen [0x38a95125c006] 5 133
  [0x1f812e5410102b403f0260b8202055807e047090404099010409712080810a020811c0010100c8005]))) (.tip
  (readGen [0x5c7093060006] 5 133
  [0xa2020813024101027803f02547020203a007e04c00040407000fc0972a08080d602081300010100c0006,
  0xfc0950008081])))) (.fork (.fork (.fork (.tip (readGen [0x38a953060b97122400a] 5 133
  [0x1f811200101025803f023848202037808204c0e040404d00fc08e120808084020812e541010070005])) (.tip
  (readGen [0x547182e5c006] 7 135 [0x7e04c0904040dc00fc097120808166020811c001010298003])))
  (.fork (.tip (readGen [0x54b971c60006] 5 133
  [0x86020813000101027c041023800202048807e04c09040406b01040971c08080c60208112001010088006,
  0xfc0970008081])) (.tip (readGen [0x92a5470e2e5c008] 6 134
  [0x8204c1704040dd01040982a08081b601f812a0010101e0003])))) (.fork (.fork (.tip (readGen
  [0x5cc182a54706] 3 131
  [0x2081300010102ec0410260a8202030007e04c0e040404500fc08900080807c01f812e5410100ec005])) (.tip
  (readGen [0x5470e2e5c006] 3 131
  [0x7c01f81305c10102f403f0260a820205d807e04a8e040408000fc0950008080c001f8112001010120008,
  0x4102544820206480820470004040c400fc0972a08081]))) (.tip (readGen [0x60b951c24006] 7 135
  [0xfc0980008081b8020812e5410101ec002])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x5cc181c24006] 3 131
  [0x20813000101019804102547020201f008204c0e040401f010409812080802a01f812e54101001c005])) (.tip
  (readGen [0x91c38a952e5c008] 4 132
  [0x54020811c241010240041025ca8202044008204c17040408700fc08e0008080dc020813038101019c007,
  0x8204b8e04040d800fc0971208081]))) (.fork (.tip (readGen [0x547171224006] 3 131
  [0x1c01f812e54101012003f0260b8202023807e04a89040402800fc08e120808046020812e381010064006,
  0xfc0890008081])) (.tip (readGen [0x547092e5c006] 3 131
  [0x9c01f812e54101032403f0260b8202063807e04b89040408e01040971c080810c01f812a0010101c8006,
  0xfc08e0008081])))) (.fork (.fork (.tip (readGen [0x171c60a951224008] 6 134
  [0x4801f81302410101c4041023848202027808204c15040403600fc095120808062020812e54101009c007,
  0x820470004040ae00fc0890008081])) (.tip (readGen [0x182e5c70e2a54008] 8 136
  [0x1f812e2410102dc001]))) (.tip (readGen [0x9306070e2e5c008] 4 132
  [0x1f812a381010320041026048202046807e04c0e0404084010408e0008080d4020812e54101019c005])))) (.fork
  (.fork (.fork (.tip (readGen [0x6070e2a54b97122400a] 5 133
  [0x7e04480040409101040971c080809401f811c241010088003])) (.tip (readGen [0xe2a54c182e5c008] 6
  134 [0x10408e1208081ae01f8130381010250002]))) (.fork (.tip (readGen [0x60b971c38006] 3
  131 [0x1601f81302410101a404102547020202f808204c00040405c01040970008080b00208112001010078007,
  0x7e04a8004040c1010408e0008081])) (.tip (readGen [0x91c38c182e5c008] 6 134
  [0x8204a8904040df01040951c08081ba01f813054101035c003])))) (.fork (.fork (.tip (readGen
  [0x5c7151224006] 7 135 [0x1f81305410100dc001])) (.tip (readGen [0x171c604892a54008] 8 136
  [0x20812e5410102dc001]))) (.tip (readGen [0x5ca951c24006] 5 133
  [0x3f02540020206d007e04b95040407900fc0982e08080ee01f81300010101d0004]))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0x54b971c24006] 3 131
  [0xc020812e541010100041025c48202011807e04709040401900fc0982e080801e01f813038101001c007,
  0x7e04b8004040ce010408e0008081])) (.tip (readGen [0x151c5c004] 4 132
  [0x54020811c001010284041025ca820204b808204b95040409201040971c080812002081305c101023c007,
  0x7e04a8904040b000fc08e1208081]))) (.fork (.tip (readGen [0x151c38b971224008] 6 134
  [0x7e04a89040407801040982a080809e01f811c2410100d8003])) (.tip (readGen [0x92e5c70e2a54008] 4
  132 [0x20811c001010360041025ca8202068008204c1704040cf00fc09712080814201f812e0010101b8005]))))
  (.fork (.fork (.tip (readGen [0x5c70e1224006] 5 133
  [0x4102540020205a007e04a89040403200fc09712080806001f81305c10100bc004])) (.tip (readGen
  [0x60a95122470e2e5c00a] 7 135 [0xfc0972a080815e020811c0010100dc002]))) (.tip (readGen
  [0x54b971c24006] 5 133
  [0x3e01f812e3810101e403f025ca8202038007e04c17040406f01040980008080d601f812e2410100c8006,
  0xfc0890008081])))) (.fork (.fork (.fork (.tip (readGen [0x182e5c70e1224008] 4 132
  [0x3801f81302410101b403f026048202020807e04a8e040402900fc09512080804801f812e241010080007,
  0x820470004040a801040890008081])) (.tip (readGen [0x171c60004] 6 134
  [0x7e04a8004040a401040972a080814001f81120010100c4003]))) (.fork (.tip (readGen
  [0x5ca951c38006] 3 131
  [0x7c020812a38101026c03f025c48202039007e04b80040406000fc0982e08080be02081120010100a0006,
  0xfc0950008081])) (.tip (readGen [0x151c38c182e5c008] 6 134
  [0x820470904040df01040951208081ba01f8130541010250003])))) (.fork (.fork (.tip (readGen
  [0x173060a951c24008] 4 132
  [0x20813000101032003f026048202024808204b95040403f01040982a080805401f8130381010040005])) (.tip
  (readGen [0x151c5c004] 4 132
  [0x78020812a2410102c003f023800202050807e04b95040409701040970008080c401f8112001010130008,
  0x41025c4820206c008204c1704040bf00fc0982e08081]))) (.tip (readGen [0x38a952e5c006] 3 131
  [0xc01f812e54101020003f0260b820203f808204700040405901040981c08080a801f8112001010064008,
  0x3f025c7020205f007e04b8e040408e010408e1208081])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readGen [0x60b82] 1 129
  [0x20813000101014804102547020201c808204c0e0404009010408900080800a020812e381010008005])) (.tip
  (readGen [0x60a8e2e5c006] 5 133
  [0x3f025ca820204b007e04c0e0404093010408e12080811201f8112001010070004]))) (.fork (.tip
  (readGen [0x60b971c24006] 5 133
  [0xac020812a00101034803f025448202028008204c15040404201040982e080806002081302410100bc006,
  0xfc08e0008081])) (.tip (readGen [0x182e5c70e2a54008] 4 132
  [0x78020812a00101027003f023800202047807e04c00040405d01040970008080b401f811200101009000a,
  0x10409812080819e01f813054101031403f025ca8202061007e0470004040bf010408e0008081])))) (.fork (.fork
  (.tip (readGen [0x54b971c24006] 5 133
  [0x1f811c001010214041026000202035808204c17040404200fc0971c080805801f8130241010088005])) (.tip
  (readGen [0x5c70e2a54006] 5 133
  [0x1f812a2410102d003f025ca8202051807e04c1704040a2010409700080813e02081120010100c8005]))) (.tip
  (readGen [0x5ca951c60006] 5 133
  [0x20812a38101027804102540020204c007e04c09040407400fc0972a08080c602081120010100ac005])))) (.fork
  (.fork (.fork (.tip (readGen [0x5ca951c24006] 3 131
  [0xe4020812a24101012003f025470202020008204c15040403e010409712080805001f81305c1010048007,
  0x7e04a8004040c900fc0970008080])) (.tip (readGen [0x181c38a952e5c008] 6 134
  [0x3f023848202056007e0470004040a000fc0971c080813401f812e381010250004]))) (.fork (.tip
  (readGen [0x5c002] 1 129
  [0x7001f812e3810101f003f025c48202032007e04700040405500fc0982e08080a401f811200101004c006,
  0xfc0951c08081])) (.tip (readGen [0x171c24c182a54008] 6 134
  [0x20811c00101036c041025ca820206a008204c1504040d300fc09812080814801f81300010101c4005])))) (.fork
  (.fork (.tip (readGen [0x5c7181224006] 7 135
  [0x8204a8004040b600fc09512080806e01f812e5410100d4003])) (.tip (readGen [0x151c384982e5c008]
  6 134 [0x4102604820206e807e0470004040b500fc097120808164020812a241010268004]))) (.tip
  (readGen [0x60a971c24006] 7 135 [0xfc0981c08080f601f81302410100dc002]))))) (.fork (.fork
  (.fork (.fork (.tip (readGen [0x182e5c704] 2 130
  [0xfa02081305c101015c04102600020202b008204c15040404400fc08900080801a01f812a38101002c006,
  0x10408e0008080])) (.tip (readGen [0x182a2470e2e5c008] 6 134
  [0x4102607020206d808204b9504040d700fc09812080815c01f811c0010101c4004]))) (.fork (.tip
  (readGen [0x60a951c38b97122400a] 5 133
  [0x2601f813054101013803f025ca8202025007e04a89040402b00fc08e12080804c0208130381010070007,
  0x7e04480040409800fc0890008081])) (.tip (readGen [0x92a5470e2e5c008] 4 132
  [0x90020812e2410102c003f02544820204b807e04a89040409201040951c080811001f812a0010101d8009,
  0x20812e54101036003f023800202068008204c1704040ca01040982a08081])))) (.fork (.fork (.tip
  (readGen [0x60b972a5470e122400a] 5 133
  [0x6202081302410101dc03f025448202026808204a89040404a01040951c080805e020812e2410100ac006,
  0x1040950008081])) (.tip (readGen [0x18122470e2e5c008] 6 134
  [0x41025470202059008204a8904040ae01040972a0808158020811c0010100c4004]))) (.tip (readGen
  [0x93060b971c38008] 4 132
  [0x1f812a00101033c04102604820204e007e04a8e040407300fc0980008080da01f812e0010101a8005])))) (.fork
  (.fork (.fork (.tip (readGen [0xe2a54b971224008] 4 132
  [0xdc020812e381010130041023848202010808204b95040401b01040982e080803401f8130381010058007,
  0x8204480040409000fc08e1208080])) (.tip (readGen [0x151c5c004] 6 134
  [0x8204b8904040cd010408e00080814a02081305c1010268003]))) (.fork (.tip (readGen [0x152e5c704]
  4 132 [0x20811c001010240041025c70202031007e04c17040405d01040980008080b40208112001010084005]))
  (.tip (readGen [0x151c24c182e5c008] 6 134
  [0x3f0260a820206e807e04b9504040db00fc0980008080f4020812e0010101d4004])))) (.fork (.fork (.tip
  (readGen [0x182e54704] 2 130
  [0x7201f813038101011003f02240020201e807e04b95040403a01040982a080801601f812e38101000c006,
  0x1040980008081])) (.tip (readGen [0x547182e5c006] 3 131
  [0x7a020812e5410102ec03f02607020203f807e04a80040405f01040971c08080a801f811200101011c008,
  0x4102604820206380820470004040c101040982a08081]))) (.tip (readGen [0x151c24004] 6 134
  [0x8204c17040407a01040972a08080f001f81300010101d4003])))))) (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [0x182e24004] 2 130
  [0x20813000101019404102547020201e808204c09040401401040981c080801a01f812e381010018005])) (.tip
  (readGen [0x91c38a952e5c008] 6 134
  [0x3f0260b820206b808204b8e04040cd00fc09812080815801f811c0010100d0004]))) (.fork (.tip
  (readGen [0x182a5c704] 4 132
  [0x2081300010103080410260a820204e807e04700040408100fc0972a08080ba0208112001010040005])) (.tip
  (readGen [0x60b971c54006] 5 133
  [0xbc020812a2410103480410260a8202061807e04c1704040a300fc0982a080814401f8112001010140006,
  0xfc08e0008081])))) (.fork (.fork (.tip (readGen [0x5c7151224006] 5 133
  [0xe001f81305c1010140041023848202027007e04b95040403200fc09512080806001f8130541010098008,
  0x41023800202056807e0448004040a300fc0951208080])) (.tip (readGen [0x5c70e2a54006] 7 135
  [0x1040971208081aa01f81305c1010298002]))) (.tip (readGen [0x24c182e5c006] 3 131
  [0x1f812a38101031c041026048202045807e04c0e0404083010408e0008080d2020812e381010198005])))) (.fork
  (.fork (.fork (.tip (readGen [0x181c38b971224008] 4 132
  [0x1f8112001010234041025470202024807e04709040402001040981c0808036020812e541010058005])) (.tip
  (readGen [0x38c182e5c006] 5 133 [0x7e04a8e04040de010408e1208081ac0208130541010258003])))
  (.fork (.tip (readGen [0x171c38004] 2 130
  [0xd0020812a381010178041025c0020202d808204b80040405701040982e08080ac0208112001010074008,
  0x3f025400202060008204700040408a00fc0971208080])) (.tip (readGen [0x92e5c70e2a54008] 8 136
  [0x1f81302410102dc001])))) (.fork (.fork (.tip (readGen [0x152e5c7181224008] 8 136
  [0x20812e0010102dc001])) (.tip (readGen [0x60b971c384892a5400a] 7 135
  [0x10409712080816c020812a241010298002]))) (.tip (readGen [0x547093060006] 7 135
  [0x1f812e001010370001]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x60b971c24006] 3
  131 [0xd202081305c101007c04102604820200f007e04709040401801040951c0808024020813054101003c007,
  0x8204700040408300fc0980008080])) (.tip (readGen [0x6070e2e5c006] 5 133
  [0x1f811c2410102a403f02380020204f007e04a8e040409800fc0951c080812601f812e541010244005]))) (.fork
  (.tip (readGen [0x151c60b971224008] 6 134
  [0x1f811200101025003f02604820203d007e04b95040404f00fc08e12080806601f811c24101009c005])) (.tip
  (readGen [0x547092e5c006] 7 135 [0x8204c1704040dc00fc08e0008081aa02081302410102cc003]))))
  (.fork (.fork (.tip (readGen [0x547181224006] 7 135
  [0x104097000808166020812e3810100d4002])) (.tip (readGen [0x15122470e2e5c008] 6 134
  [0x7e04c1704040df01040982a080815c020811c0010100d8003]))) (.tip (readGen [0x60b971c24006] 5
  133 [0xa401f812a3810101dc0410260b8202038008204c15040406f00fc0982e080806001f81302410100bc006,
  0xfc0950008081])))) (.fork (.fork (.fork (.tip (readGen [0x5c70e1224006] 3 131
  [0xd801f812e24101010003f025470202014007e04a89040402300fc09712080803e01f81305c1010078008,
  0x41023800202053808204480040409b00fc0971208080])) (.tip (readGen [0x5c702] 5 133
  [0x3f025400202051808204b95040409f00fc09800080813c01f81120010100c0004]))) (.fork (.tip
  (readGen [0x54c182e5c706] 5 133
  [0x3f026000202061808204c17040409f010408e00080812c0208112001010108004])) (.tip (readGen
  [0x24a951c38c182e5c00a] 7 135 [0x208130541010370001])))) (.fork (.fork (.tip (readGen
  [0x60b951c24006] 3 131
  [0x8e01f813024101011c041025ca820201f007e04c15040401200fc0981c080801e01f812e38101001c006,
  0x1040980008081])) (.tip (readGen [0x151c38c182e5c008] 4 132
  [0x94020811c00101031403f0260a820205f808204c17040409700fc0951c080812a01f811200101012c006,
  0x1040951208081]))) (.tip (readGen [0x38c182e5c006] 3 131
  [0x16020811c24101020c0410260b8202040008204c15040407f00fc08e0008080b801f8112001010060008,
  0x3f02547020205e807e04c17040408c00fc0981c08081]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [0x54b973060706] 3 131
  [0x4102607020202c808204c00040405401040971c0808076020811200101001c004])) (.tip (readGen
  [0x91c38c182e5c008] 4 132
  [0x9401f81302410102a003f02384820204a807e04c15040408700fc0982e080810801f811c0010101b4006,
  0x1040951c08081]))) (.fork (.tip (readGen [0x152e5c704] 2 130
  [0x8001f811c0010101f803f025ca820202d808204c170404044010408900080801c020813038101000c006,
  0x1040970008081])) (.tip (readGen [0x182e5c70e2a54008] 6 134
  [0x20813024101035003f0260b8202052808204b8004040a000fc08e00080812801f811200101009c005])))) (.fork
  (.fork (.tip (readGen [0x171c38a951224008] 4 132
  [0xdc020811c24101013003f025448202017008204b95040402501040982e0808048020812e241010084008,
  0x41023800202055007e0448004040a100fc0971208080])) (.tip (readGen [0x171c54004] 6 134
  [0x3f025448202069807e04b9504040a501040982a080814802081120010100d8004]))) (.tip (readGen
  [0x151c60004] 6 134 [0x41025c70202050008204b80040409a00fc0981208080ea02081120010100b4004]))))
  (.fork (.fork (.fork (.tip (readGen [0x171224004] 2 130
  [0x1f8112001010228041025470202023007e04709040401d01040971c080802e02081305c1010050005])) (.tip
  (readGen [0x182a5470e2e5c008] 6 134
  [0x4102604820206d807e0470904040ae01040972a080812801f811200101013c004]))) (.fork (.tip
  (readGen [0x6070e2e5c006] 3 131
  [0x1801f813038101020003f026048202033007e04700040405800fc0972a08080a801f8112001010054007,
  0x7e04a8e04040bb01040981c08081])) (.tip (readGen [0x5c7092a54006] 7 135
  [0xfc0972a08081aa01f81302410102d8002])))) (.fork (.fork (.tip (readGen
  [0x60b971c38a95122400a] 7 135 [0x820448004040a601040972a080806e020812e2410100d4003])) (.tip
  (readGen [0x151c604892e5c008] 8 136 [0x1f811c0010102dc001]))) (.tip (readGen
  [0x24c182e5ca951c3800a] 5 133 [0x7e04a8004040d901040980008080ee020812e0010101d0003]))))) (.fork
  (.fork (.fork (.fork (.tip (readGen [0x60b972a54706] 3 131
  [0x7a02081305c101018004102600020202f807e04a8e040405c00fc0982a080807601f8112001010048006,
  0xfc0950008081])) (.tip (readGen [0x182e5c004] 4 132
  [0x1f811c2410102a003f02380020204e007e04c0e040409500fc0951c080811e01f812e381010234005]))) (.fork
  (.tip (readGen [0x5470e3060b97122400a] 5 133
  [0x1f811200101037803f02544820203b807e04709040405001040982e080809c0208130541010134005])) (.tip
  (readGen [0x92a5470e2e5c008] 6 134
  [0x20813054101036c03f023800202069808204b9504040cd010409812080816401f812a0010101e0005])))) (.fork
  (.fork (.tip (readGen [0x172a547181224008] 6 134
  [0x20812a0010102c804102604820203c007e04a89040404f01040951c0808062020812e5410100b4005])) (.tip
  (readGen [0xe2a544982e5c008] 6 134
  [0xbe01f813024101035c03f025ca8202057007e04b8904040ac00fc08e120808134020811c0010100cc006,
  0x1040982a08081]))) (.tip (readGen [0x152e5c7093060008] 6 134
  [0x3f025c0020206a008204c0904040a000fc0971c08080ea01f81300010100d0004])))) (.fork (.fork (.fork
  (.tip (readGen [0x38b971224006] 5 133
  [0x7e04709040407001040951c080809c01f8130541010070003])) (.tip (readGen [0x171c38004] 4 132
  [0x3f025400202050808204b80040409d01040982e080813801f81120010100b8004]))) (.fork (.tip
  (readGen [0x5c702] 3 131
  [0x88020812e00101026c041023800202040007e04c17040405c01040982a080808a0208112001010100006,
  0xfc0950008081])) (.tip (readGen [0x24c182a5470e2e5c00a] 7 135
  [0xfc0972a08081b801f81300010101ec002])))) (.fork (.fork (.tip (readGen [0x182e54704] 4 132
  [0x4102600020205e007e04c17040406201040981c08080ba01f81120010100fc004])) (.tip (readGen
  [0x182a5470e2e5c008] 4 132
  [0x84020812e5410102f003f0260a820204b807e04c0e040408100fc0950008080c201f8112001010124007,
  0x8204c0904040c8010408e0008081]))) (.tip (readGen [0x173060a951c24008] 8 136 []))))))
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x152e5cc181c24008] 4 132
  [0x41026000202033808204b8e040403f00fc0981c08080420208130241010058004])) (.tip (readGen
  [0x2470e2a54c182e5c00a] 5 133
  [0x9801f81302410102ac03f02384820204b008204b95040408901040982e080810a01f811c0010101bc008,
  0x4102607020206c808204c1504040d601040981c08081]))) (.fork (.tip (readGen
  [0x151c60b971224008] 4 132
  [0x9601f812e54101012403f025448202014807e04709040402401040981c080803401f812e381010058007,
  0x7e04480040408f00fc0982a08080])) (.tip (readGen [0x151c24c182e5c008] 4 132
  [0x9401f812e54101032003f026048202047808204c0e040408700fc0950008080e6020812e38101019c007,
  0x7e0470004040cf00fc0982a08081])))) (.fork (.fork (.tip (readGen [0x60b971c38a95122400a] 7
  135 [0x820470004040af00fc08900080814c01f812e2410100d4003])) (.tip (readGen [0xe125c004] 4
  132 [0x60020812a2410102a80410260b8202054007e04b8904040880104097120808108020811c0010100b8006,
  0x1040951c08081]))) (.tip (readGen [0x24c181c38a952e5c00a] 5 133
  [0x3f025c70202066008204c09040409100fc0981c080810a020811c0010101ac004])))) (.fork (.fork (.fork
  (.tip (readGen [0x38b971224006] 3 131
  [0x9001f811c24101010003f02384820200f807e04b95040401900fc0982e080803001f8130381010054008,
  0x3f022400202046007e04709040406c01040951c08080])) (.tip (readGen [0x5470e2e5c006] 5 133
  [0x1f812a24101032c041023800202051808204b95040409900fc0982a08081300208112001010138005]))) (.fork
  (.tip (readGen [0x5c702] 3 131
  [0x20812a381010180041025ca820202c807e04c00040405800fc0982a080808a020811200101007c007,
  0x8204700040408c00fc08e0008081])) (.tip (readGen [0x2470e2a54c182e5c00a] 7 135
  [0x1040981c08081b801f81302410102bc002])))) (.fork (.fork (.tip (readGen [0x171c60a951224008]
  8 136 [])) (.tip (readGen [0x604892e5c70e2a5400a] 9 137 []))) (.tip (readGen
  [0x182e5ca951c24008] 6 134 [0x7e04a8004040dd00fc0982a08080f401f81305c10101e0003]))))) (.fork
  (.fork (.fork (.fork (.tip (readGen [0x153060b971c24008] 4 132
  [0x8201f81303810100fc041026048202012008204c17040402100fc08e12080803401f812e541010040008,
  0x3f026000202067808204700040408701040982a08080])) (.tip (readGen [0x547182e5c006] 5 133
  [0x56020811c001010288041025ca820204c007e04c0e040409601040972a0808126020812e381010244008,
  0x410260a820206f007e04a8904040b100fc08e1208081]))) (.fork (.tip (readGen
  [0x60a951c38b97122400a] 7 135 [0xfc0981208080f601f811c2410100dc002])) (.tip (readGen
  [0x24c182e5c70e2a5400a] 5 133
  [0xb20208130541010348041025ca8202068807e04c0904040a200fc0980008080de020812e0010101ac006,
  0x10408e0008081])))) (.fork (.fork (.tip (readGen [0x182e5c70e1224008] 6 134
  [0x8204a8004040b500fc09512080806601f812e2410100c4003])) (.tip (readGen [0xe2a544982e5c008] 8
  136 []))) (.tip (readGen [0x153060b971c24008] 6 134
  [0x1f813000101035003f02607020203d007e04b95040407100fc0982e080806801f81302410100cc005])))) (.fork
  (.fork (.fork (.tip (readGen [0x171c24004] 4 132
  [0xd401f812a3810100a803f025ca8202010808204c09040402000fc08e1208080360208130541010040007,
  0x8204700040408400fc0980008080])) (.tip (readGen [0x152e5c704] 6 134
  [0x7e04b8004040a5010409800080814001f81120010100d0003]))) (.fork (.tip (readGen
  [0x182e5ca951c38008] 4 132
  [0x7e020812a0010102f004102547020204e007e04c09040407300fc0970008080c202081120010100a4006,
  0xfc0950008081])) (.tip (readGen [0x544891c38c182e5c00a] 7 135 [0x1f81305410102bc001]))))
  (.fork (.fork (.tip (readGen [0x60b951c24006] 5 133
  [0x41026000202066007e04c09040404a01040981c080808401f81305c10100b0004])) (.tip (readGen
  [0x547182e5c006] 5 133
  [0x6201f811c0010102880410260b820204c807e04b95040409800fc0981c080812c01f8112001010134009,
  0x20813024101036404102604820206600820470004040c301040951208081]))) (.tip (readGen
  [0xe2a54c182e5c008] 4 132
  [0x2001f813038101023c041023848202043807e04b95040408100fc08e0008080ba01f8112001010068008,
  0x3f02607020205f807e04c15040409500fc0982e08081])))))))))

/-- The kept slots of step 13. -/
noncomputable def step13Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 0 1 [])) (.tip (readKept 281 1 [0x8204a80040401c00fc0800068002]))) (.fork (.tip
  (readKept 142 1 [])) (.tip (readKept 434 1 [])))) (.fork (.fork (.tip (readKept 70 1
  [0x410200082010408001a4041023800202020807e040006001f81303810100a4005])) (.tip (readKept 355 1
  [0x208136541010174001]))) (.fork (.tip (readKept 212 1 [0x208136541010168001])) (.tip (readKept
  504 1 [0x208136601010148001]))))) (.fork (.fork (.fork (.tip (readKept 36 1
  [0x1f813054101021c0410260a8202042007e04000d402081303810100ec004])) (.tip (readKept 317 1 [])))
  (.fork (.tip (readKept 179 1 [])) (.tip (readKept 466 1 [])))) (.fork (.fork (.tip (readKept 109 1
  [])) (.tip (readKept 397 1 []))) (.tip (readKept 248 1 [0x7e04c00040407800fc0800124002])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 18 1 [0x1040800004001])) (.tip (readKept 297 1 [])))
  (.fork (.tip (readKept 160 1 [])) (.tip (readKept 450 1 [])))) (.fork (.fork (.tip (readKept 87 1
  [0x8204a89040408401040800188002])) (.tip (readKept 379 1 [0x20813654101008c001]))) (.fork (.tip
  (readKept 231 1 [0x1f81365410100b4001])) (.tip (readKept 522 1 [0x208136601010150001]))))) (.fork
  (.fork (.fork (.tip (readKept 57 1 [0x2081366010101ac001])) (.tip (readKept 337 1 []))) (.fork
  (.tip (readKept 193 1 [])) (.tip (readKept 485 1 [])))) (.fork (.fork (.tip (readKept 123 1
  [0x1f8136541010130001])) (.tip (readKept 416 1 []))) (.tip (readKept 263 1 [])))))) (.fork (.fork
  (.fork (.fork (.fork (.tip (readKept 9 1 [])) (.tip (readKept 288 1
  [0x7e04c00040400b00fc0800008002]))) (.fork (.tip (readKept 151 1
  [0x7e04000d202081303810100a4002])) (.tip (readKept 444 1 [0x208136541010224001])))) (.fork (.fork
  (.tip (readKept 81 1 [0x208136541010158001])) (.tip (readKept 369 1 []))) (.fork (.tip (readKept
  221 1 [])) (.tip (readKept 511 1 [0x3f020004801040982a080803801f812a001010064003]))))) (.fork
  (.fork (.fork (.tip (readKept 47 1 [])) (.tip (readKept 327 1 []))) (.fork (.tip (readKept 184 1
  [])) (.tip (readKept 476 1 [0x208136601010240001])))) (.fork (.fork (.tip (readKept 119 1 []))
  (.tip (readKept 404 1 []))) (.tip (readKept 258 1 []))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 28 1 [0xfc0800020001])) (.tip (readKept 307 1 [0xfc0800048001]))) (.fork (.tip (readKept
  169 1 [0x10408000f8001])) (.tip (readKept 455 1
  [0xfc08e00080811201f8100039008204c15040406100fc0950008080b401f8130001010144005])))) (.fork (.fork
  (.tip (readKept 99 1 [0x41020008600fc080004c002])) (.tip (readKept 388 1
  [0x7e0400088020812a00101008c002]))) (.tip (readKept 239 1 [0xfc08000bc001])))) (.fork (.fork
  (.fork (.tip (readKept 62 1 [0x41023848202040807e04480040405d00fc0800040003])) (.tip (readKept 341
  1 [0xfc09b2a0808122020813654101020c002]))) (.fork (.tip (readKept 201 1
  [0x2081000320082040007801f8130381010058003])) (.tip (readKept 495 1 [0x2081366010101d4001]))))
  (.fork (.fork (.tip (readKept 133 1 [])) (.tip (readKept 425 1 []))) (.tip (readKept 272 1
  [0xfc0800088001]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 4 1
  [0x7e04c0e040401d00fc080001c002])) (.tip (readKept 285 1 [0x208136541010050001]))) (.fork (.tip
  (readKept 146 1 [0x410260a820202a807e0400074020812a3810100a4003])) (.tip (readKept 438 1
  [0x10408000dc001])))) (.fork (.fork (.tip (readKept 76 1
  [0x3f026048202043807e04c09040407800fc0800140003])) (.tip (readKept 365 1 [0x2081365410101f8001])))
  (.fork (.tip (readKept 217 1 [0x20813660101016c001])) (.tip (readKept 508 1 []))))) (.fork (.fork
  (.fork (.tip (readKept 43 1 [0x208136601010154001])) (.tip (readKept 319 1 []))) (.fork (.tip
  (readKept 181 1 [])) (.tip (readKept 470 1 [0x3f0260a8202048007e04000e8020812a381010100003]))))
  (.fork (.fork (.tip (readKept 113 1 [0x10408001d8001])) (.tip (readKept 402 1 []))) (.tip
  (readKept 253 1 [0x10408000c0001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 23 1
  [0xfc0800024001])) (.tip (readKept 299 1 []))) (.fork (.tip (readKept 165 1 [])) (.tip (readKept
  452 1 [])))) (.fork (.fork (.tip (readKept 95 1 [])) (.tip (readKept 383 1 []))) (.tip (readKept
  235 1 [])))) (.fork (.fork (.fork (.tip (readKept 60 1
  [0x104089000808122020811c24101021003f0224002020418082040009e02081303810100e0005])) (.tip (readKept
  339 1 []))) (.fork (.tip (readKept 198 1 [0x208136541010164001])) (.tip (readKept 489 1
  [0x104080012c001])))) (.fork (.fork (.tip (readKept 128 1 [])) (.tip (readKept 419 1
  [0x3f02544820203f007e04c09040401c00fc0800054003]))) (.tip (readKept 268 1 [])))))) (.fork (.fork
  (.fork (.fork (.fork (.tip (readKept 13 1 [0x8204c0e040404e00fc0800038002])) (.tip (readKept 292 1
  [0x1040800030001]))) (.fork (.tip (readKept 156 1 [0x1f8136541010204001])) (.tip (readKept 448 1
  [])))) (.fork (.fork (.tip (readKept 85 1 [])) (.tip (readKept 374 1 [0xfc08000d4001]))) (.fork
  (.tip (readKept 225 1 [0x1040800170001])) (.tip (readKept 518 1 [0x20813654101002c001]))))) (.fork
  (.fork (.fork (.tip (readKept 52 1 [0x2081365410100e0001])) (.tip (readKept 331 1
  [0x8204000c001f811c241010104002]))) (.fork (.tip (readKept 189 1 [0x208136601010214001])) (.tip
  (readKept 481 1 [0x20813654101023c001])))) (.fork (.fork (.tip (readKept 121 1 [])) (.tip
  (readKept 406 1 [0x208136541010094001]))) (.tip (readKept 260 1 []))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 33 1 [])) (.tip (readKept 312 1
  [0x20812a38101024003f023848202041807e04700040407800fc0800178004]))) (.fork (.tip (readKept 175 1
  [0x208136541010234001])) (.tip (readKept 461 1 [0x7e04a80040407701040800114002])))) (.fork (.fork
  (.tip (readKept 105 1 [0x1f8136541010160001])) (.tip (readKept 393 1 [0x208136541010090001])))
  (.tip (readKept 244 1 [])))) (.fork (.fork (.fork (.tip (readKept 67 1 [])) (.tip (readKept 351 1
  [0x208136541010134001]))) (.fork (.tip (readKept 207 1 [0x7e04c00040405b00fc08000d0002])) (.tip
  (readKept 500 1 [0x2081365410101a0001])))) (.fork (.fork (.tip (readKept 137 1
  [0x410260a8202015007e040003e01f812a381010058003])) (.tip (readKept 429 1
  [0x7e04a89040402400fc0800028002]))) (.tip (readKept 277 1 [0x104080004c001])))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readKept 2 1 [])) (.tip (readKept 283 1 []))) (.fork
  (.tip (readKept 144 1 [])) (.tip (readKept 436 1 [])))) (.fork (.fork (.tip (readKept 71 1 []))
  (.tip (readKept 363 1 [0x1f81365410101f4001]))) (.fork (.tip (readKept 214 1
  [0x7e04000780208130381010058002])) (.tip (readKept 506 1 [0x208136541010108001]))))) (.fork (.fork
  (.fork (.tip (readKept 40 1 [0xfc0800044001])) (.tip (readKept 318 1
  [0x20811c24101024403f023848202041808204000f601f8130381010100004]))) (.fork (.tip (readKept 180 1
  [0x1040982a080811a01f81120010101f4041020006300fc0951208080b001f812a241010050005])) (.tip (readKept
  468 1 [])))) (.fork (.fork (.tip (readKept 111 1 [])) (.tip (readKept 399 1
  [0x8204c09040405200fc08000c8002]))) (.tip (readKept 251 1 [0x2081365410101b4001]))))) (.fork
  (.fork (.fork (.fork (.tip (readKept 21 1 [0x208136601010074001])) (.tip (readKept 298 1
  [0x41020007a00fc08e0008080ee0208130381010164003]))) (.fork (.tip (readKept 161 1
  [0x2081305410101dc03f0260a820202d807e040007a01f81303810100b0004])) (.tip (readKept 451 1
  [0x10409812080811e0208100044007e04c15040407d010408e0008080e601f8130381010174005])))) (.fork (.fork
  (.tip (readKept 93 1 [0x20813654101022c001])) (.tip (readKept 381 1 []))) (.fork (.tip (readKept
  233 1 [0x2081365410100b8001])) (.tip (readKept 524 1 [0x1f8136601010034001]))))) (.fork (.fork
  (.fork (.tip (readKept 59 1 [])) (.tip (readKept 338 1
  [0x1040951c08081220208100047007e04a8e0404083010408001f0004]))) (.fork (.tip (readKept 195 1
  [0x7e04c0e040406500fc0800080002])) (.tip (readKept 487 1 [])))) (.fork (.fork (.tip (readKept 125
  1 [0x20813654101005c001])) (.tip (readKept 418 1 []))) (.tip (readKept 266 1 [])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readKept 11 1 [])) (.tip (readKept 290 1 []))) (.fork (.tip
  (readKept 154 1 [0x20813660101021c001])) (.tip (readKept 446 1 [0x2081366010101c4001])))) (.fork
  (.fork (.tip (readKept 83 1 [])) (.tip (readKept 371 1 [0x1040800198001]))) (.fork (.tip (readKept
  223 1 [])) (.tip (readKept 512 1 [0x82040005001f812a001010050002]))))) (.fork (.fork (.fork (.tip
  (readKept 49 1 [0x7e04c0e040406b00fc08000ac002])) (.tip (readKept 329 1 []))) (.fork (.tip
  (readKept 187 1 [])) (.tip (readKept 478 1
  [0x10408001fc03f02544820203e8082040005001f812a001010050004])))) (.fork (.fork (.tip (readKept 120
  1 [0x41025448202026008204480040403601040800060003])) (.tip (readKept 405 1
  [0x10408e1208080fc020813024101010803f0200026010409512080804a0208130541010034005]))) (.tip
  (readKept 259 1 [0x20810003c808204c00040406d010408900080808601f812a381010050004]))))) (.fork
  (.fork (.fork (.fork (.tip (readKept 31 1 [0x208136601010138001])) (.tip (readKept 310 1 [])))
  (.fork (.tip (readKept 172 1 [0x3f0260a8202046007e04000d801f812a3810100e0003])) (.tip (readKept
  459 1 [0x2081365410101cc001])))) (.fork (.fork (.tip (readKept 102 1
  [0x7e04a89040408d00fc080015c002])) (.tip (readKept 391 1 [0x1f81365410100d8001]))) (.tip (readKept
  242 1 [0x208136541010100001])))) (.fork (.fork (.fork (.tip (readKept 64 1 [])) (.tip (readKept
  343 1 [0x20813654101014c001]))) (.fork (.tip (readKept 202 1 [])) (.tip (readKept 497 1
  [0x8204a8904040360104080009c002])))) (.fork (.fork (.tip (readKept 135 1 [])) (.tip (readKept 427
  1 []))) (.tip (readKept 275 1 [0x208136541010064001]))))))) (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readKept 7 1 [0x208136541010058001])) (.tip (readKept 287 1 []))) (.fork (.tip
  (readKept 149 1 [0x2081365410100ec001])) (.tip (readKept 441 1
  [0x3f0260a8202038807e04000ce01f812a381010164003])))) (.fork (.fork (.tip (readKept 79 1
  [0x1f8136541010210001])) (.tip (readKept 367 1 []))) (.fork (.tip (readKept 219 1
  [0x1f8136541010144001])) (.tip (readKept 510 1 []))))) (.fork (.fork (.fork (.tip (readKept 45 1
  [])) (.tip (readKept 320 1
  [0x1040981c080811e02081305410101b803f020005f00fc08e1208080ba0208130541010148005]))) (.fork (.tip
  (readKept 182 1 [0x41023848202045808204480040404d00fc08000cc003])) (.tip (readKept 473 1
  [0x1040800118001])))) (.fork (.fork (.tip (readKept 116 1 [0xfc0800078001])) (.tip (readKept 403 1
  [0x4102384820203e808204a89040406e0104080006c003]))) (.tip (readKept 256 1
  [0x2081366010101e0001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 26 1
  [0x2081366010100a8001])) (.tip (readKept 300 1
  [0x1f81305410102440420260a8202041807e04700040405100fc08000c4004]))) (.fork (.tip (readKept 167 1
  [])) (.tip (readKept 454 1 [])))) (.fork (.fork (.tip (readKept 97 1 [])) (.tip (readKept 385 1
  [0x8204000e001f812a00101010c002]))) (.tip (readKept 237 1 [])))) (.fork (.fork (.fork (.tip
  (readKept 61 1 [])) (.tip (readKept 340 1
  [0x7e040011001f8100037807e04c0e040405d01040982a08080a8020812a38101014c005]))) (.fork (.tip
  (readKept 200 1 [])) (.tip (readKept 492 1 [0x3f020008000fc0982a08080ea01f812a0010101b4003]))))
  (.fork (.fork (.tip (readKept 131 1 [])) (.tip (readKept 423 1 [0x20813654101000c001]))) (.tip
  (readKept 270 1 [])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 16 1
  [0x2081365410100a4001])) (.tip (readKept 295 1 [0x208136601010194001]))) (.fork (.tip (readKept
  158 1 [])) (.tip (readKept 449 1 [0x3f020008e01040982a0808112020812a0010100b4003])))) (.fork
  (.fork (.tip (readKept 86 1
  [0xfc08e12080811a01f8100045008204c1504040850104098120808102020812a241010158005])) (.tip (readKept
  377 1 [0x1f813654101010c001]))) (.fork (.tip (readKept 228 1 [0x8204a80040408900fc08000fc002]))
  (.tip (readKept 520 1 [0x208136601010070001]))))) (.fork (.fork (.fork (.tip (readKept 54 1
  [0x104080003c001])) (.tip (readKept 334 1 [0x7e04c0e040408300fc0800128002]))) (.fork (.tip
  (readKept 191 1 [])) (.tip (readKept 483 1 [0x20813654101011c001])))) (.fork (.fork (.tip
  (readKept 122 1 [0x41022400202012008204a89040401700fc0800014003])) (.tip (readKept 414 1
  [0x208136541010018001]))) (.tip (readKept 261 1
  [0x41026000202034007e04c15040404c00fc0800084003]))))) (.fork (.fork (.fork (.fork (.tip (readKept
  35 1 [])) (.tip (readKept 315 1 [0x2081365410101b8001]))) (.fork (.tip (readKept 177 1
  [0x208136601010230001])) (.tip (readKept 464 1 [0x208136601010184001])))) (.fork (.fork (.tip
  (readKept 107 1 [0x2081365410100e4001])) (.tip (readKept 395 1 [0x208136241010104001]))) (.tip
  (readKept 246 1 [])))) (.fork (.fork (.fork (.tip (readKept 69 1 [])) (.tip (readKept 353 1
  [0x20813660101020c001]))) (.fork (.tip (readKept 210 1 [0x1f81365410101dc001])) (.tip (readKept
  502 1 [0x208136541010010001])))) (.fork (.fork (.tip (readKept 140 1 [0x2081365410100b0001]))
  (.tip (readKept 432 1 [0x208136541010000001]))) (.tip (readKept 280 1 [])))))))))

/-- The pivots of step 13. -/
noncomputable def step13Pivots : Store Pivot :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 430 433 1 1 [] [])) (.tip (readPivot 488 494 1 1 [0x1040982a08080ea020812a0010101b4002]
  [0x60418201040981208a80040817700fc08e2a00181044403e0254c0006041070104095300018101c8007,
  0x2081305410e000810402600bf2a05f8002fc18007b403f0254c09]))) (.tip (readPivot 240 243 1 1 [] [])))
  (.fork (.tip (readPivot 194 197 1 (-1) [] [0xe02fc0800310001])) (.tip (readPivot 328 333 1 (-1)
  [0x1f811c241010104001] [0x1f812a38483020ed0903040800530041023848006040fe00fc0981c2418103c0004]))))
  (.fork (.fork (.fork (.tip (readPivot 66 68 1 1 [] [0x1b0304080010c001])) (.tip (readPivot 474 477
  1 1 [] [0xd4020813054101075c03f0254482020b3007e04a89040415a01040951c080828401f812a001010458006,
  0xfc08e0008083]))) (.tip (readPivot 72 78 1 (-1) [] [0x902fc0800134001]))) (.fork (.tip (readPivot
  245 255 1 (-1) [] [0x2fc08003f8001])) (.tip (readPivot 382 387 1 (-1) [0x1f812a00101010c001]
  [0xc102001820104095300018105dc002]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 10 30 1 1 []
  [0xe03040800074001])) (.tip (readPivot 360 362 1 1 [] [0x1b030408005a4001]))) (.tip (readPivot 515
  517 1 (-1) [] [0x1b02fc0800810001]))) (.fork (.tip (readPivot 509 514 1 (-1)
  [0x1f812a001010050001] [0xc10200201010409530001810444002])) (.tip (readPivot 493 501 1 1 []
  [0x41023800202102008204c1504041f200fc09812080830a01f8130001010428004])))) (.fork (.fork (.tip
  (readPivot 127 129 1 (-1) [] [0x1b02fc0800200001])) (.tip (readPivot 100 106 1 1 []
  [0x10409800080822201f813024101019c002]))) (.fork (.tip (readPivot 50 53 1 1 [] [])) (.tip
  (readPivot 254 257 1 1 []
  [0x3f0254002020f5008204480040417400fc0951c080822c02081300010103e4004])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readPivot 498 503 1 (-1) [] [])) (.tip (readPivot 74 80 1 (-1) []
  [0x20811c0010104e403f02600020207c808204c09040404d00fc08e1208080800208130541010098005]))) (.tip
  (readPivot 384 390 1 (-1) [0x1f812a00101008c001] [0xc102001850104095120018101d4002]))) (.fork
  (.tip (readPivot 389 394 1 (-1) [] [0xfc09512080835c020811200101020c002])) (.tip (readPivot 204
  206 1 (-1) [] [0x1b02fc0800334001])))) (.fork (.fork (.tip (readPivot 278 286 1 (-1) [] [])) (.tip
  (readPivot 346 523 1 (-1) [] [0x10409512080840201f811c241010664002]))) (.fork (.tip (readPivot 203
  209 1 1 [] [0x3040800340001])) (.tip (readPivot 469 472 1 (-1) [0x1f812a381010100001]
  [0xe0304080075c03f02547023024102053c0410254c0e060413900fc08e2a0018103e4004]))))) (.fork (.fork
  (.fork (.fork (.tip (readPivot 192 294 1 (-1) [] [0xe02fc0800494001])) (.tip (readPivot 170 178 1
  1 [] [0xb401f812a2410104580410260a8202056807e04a89040406400fc08e1208080b0020812a381010100006,
  0xfc0890008082]))) (.tip (readPivot 114 124 1 (-1) []
  [0x8204a8004041f200fc09512080810002081302410101d4003]))) (.fork (.tip (readPivot 138 141 1 (-1) []
  [])) (.tip (readPivot 168 174 1 (-1) [0x20812a3810100e0001]
  [0x7e04a8e0424002040a78e030408002b403f0238a89060404d010409530381810100004])))) (.fork (.fork (.tip
  (readPivot 513 521 1 1 [] [0x1f812a00101046c001])) (.tip (readPivot 222 227 1 (-1) []
  [0x2fc0800388001]))) (.fork (.tip (readPivot 159 216 1 (-1) [0x1f8130381010058001]
  [0x1502fc080035c03f026070006040c400fc0982a38181022803f026070212001020038004])) (.tip (readPivot
  345 347 1 (-1) [] [0x1b02fc0800568001]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 289 291 1 1 [] [0x1b03040800488001])) (.tip (readPivot 73 75 1 1 []
  [0x1b03040800128001]))) (.tip (readPivot 325 507 1 1 [] [0xfc09812080833801f811c001010428002])))
  (.fork (.tip (readPivot 271 274 1 1 [] [0x3040800444001])) (.tip (readPivot 84 89 1 1 []
  [0x1503040800160001])))) (.fork (.fork (.tip (readPivot 236 309 1 (-1) [] [0xe02fc08004d0001]))
  (.tip (readPivot 322 505 1 (-1) [] [0x1040951c080840201f812a241010664002]))) (.fork (.tip
  (readPivot 398 401 1 1 [] [0x903040800640001])) (.tip (readPivot 456 458 1 (-1) []
  [0x1b02fc0800724001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 428 431 1 1 []
  [0x9030408006b8001])) (.tip (readPivot 90 92 1 1 [] [0x1b0304080016c001]))) (.tip (readPivot 330
  336 1 (-1) [] [0xe02fc080053c001]))) (.fork (.tip (readPivot 24 27 1 1 []
  [0xfc0982a080811401f81120010100a4002])) (.tip (readPivot 37 39 1 (-1) [] [0x1b02fc0800098001]))))
  (.fork (.fork (.tip (readPivot 282 284 1 (-1) [] [0x1b02fc080046c001])) (.tip (readPivot 208 213 1
  1 [] [0x410238002020a7807e04c0904040f901040951c08081ca0208112001010134004]))) (.fork (.tip
  (readPivot 145 148 1 1 [0x1f812a3810100a4001]
  [0x7e04a8e0460002040780e02fc080024c03f0254702302410200c8003])) (.tip (readPivot 301 303 1 1 []
  [0x1b030408004b8001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 412 415 1 (-1) []
  [0x20811c00101020c001])) (.tip (readPivot 96 101 1 1 [0xfc080004c001]
  [0x240c10005f820008b0903040800190002]))) (.tip (readPivot 467 475 1 (-1) []
  [0x1502fc0800768001]))) (.fork (.tip (readPivot 411 413 1 (-1) [] [0x1b02fc0800670001])) (.tip
  (readPivot 368 373 1 1 [] [0x30408005d0001])))) (.fork (.fork (.tip (readPivot 5 8 1 1 []
  [0x208112001010038001])) (.tip (readPivot 77 82 1 (-1) []
  [0x10408e00080832002081120010105dc002]))) (.fork (.tip (readPivot 386 392 1 (-1) []
  [0xfc0951208083e40208112001010200002])) (.tip (readPivot 110 115 1 (-1) []
  [0x902fc08001c8001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 12 15 1 (-1) []
  [0xe02fc0800038001])) (.tip (readPivot 357 359 1 (-1) [] [0x1b02fc0800598001]))) (.tip (readPivot
  29 32 1 1 [] [0x4102380020209a007e04709040403701040951c080805201f8130381010038004]))) (.fork (.tip
  (readPivot 229 234 1 (-1) [] [0x1f8130241010444001])) (.tip (readPivot 313 316 1 (-1) []
  [0xfc09812080832001f8130541010514002])))) (.fork (.fork (.tip (readPivot 112 118 1 (-1) []
  [0x902fc08001d4001])) (.tip (readPivot 311 314 1 (-1) [] [0x1802fc08004e4001]))) (.fork (.tip
  (readPivot 166 171 1 (-1) [] [0x1502fc08002a8001])) (.tip (readPivot 361 366 1 1 []
  [0x3f026048202102007e04a8904041a5010408e00080830a02081120010102ec004])))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readPivot 1 20 1 1 [] [0xe0304080004c001])) (.tip (readPivot 38
  157 1 1 [] [0x3f0260002020f6808204700040414501040982a08080e401f811c24101010c004]))) (.tip
  (readPivot 308 396 1 (-1) [] [0xfc08e0008081fc02081303810103c0002]))) (.fork (.tip (readPivot 265
  267 1 (-1) [] [0x1b02fc0800428001])) (.tip (readPivot 462 465 1 1 [] [0x20812a2410107a8001]))))
  (.fork (.fork (.fork (.tip (readPivot 143 42 1 (-1) [] [0x1502fc08000a4001])) (.tip (readPivot 332
  342 1 (-1) [0xfc080020c001]
  [0xe801f812a3810105980410260702020a7807e04709040413900fc0982a08082620208112001010100006,
  0xfc08e0008082]))) (.tip (readPivot 163 220 1 (-1) [] [0x1f811c0010104c4001]))) (.fork (.tip
  (readPivot 304 306 1 (-1) [] [0x1b02fc08004c4001])) (.tip (readPivot 439 447 1 (-1) []
  [0x20812a2410107680410238002020e7007e04c1504041ba00fc0950008081c401f81120010102a8005]))))) (.fork
  (.fork (.fork (.fork (.tip (readPivot 134 25 1 1 [] [0x1503040800060001])) (.tip (readPivot 442
  445 1 1 []
  [0x20813024101075c0410238002020e4807e04c0e040413100fc0950008081ca01f81120010102b4005]))) (.tip
  (readPivot 247 250 1 (-1) [] [0x2fc08003e4001]))) (.fork (.tip (readPivot 14 17 1 (-1) [] []))
  (.tip (readPivot 34 153 1 1 [0x1f81303810100a4001]
  [0x1f81303800302078150304080026003f0260a8e060409300fc0981c2418100c8004])))) (.fork (.fork (.tip
  (readPivot 273 276 1 1 [] [])) (.tip (readPivot 196 199 1 (-1) []
  [0x7e04c0904040f000fc08e0008081a001f81120010100c8003]))) (.fork (.tip (readPivot 103 108 1 1 []
  [0x410254002020d2808204c09040411b00fc095120808176020812a3810101d4004])) (.tip (readPivot 262 264 1
  1 [] [0x1b0304080041c001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 130 132 1 1 []
  [0x1b0304080020c001])) (.tip (readPivot 88 190 1 (-1) []
  [0x20811c00101066403f0224002020c1007e04a890404107010408e12080817001f812a2410101c8005]))) (.tip
  (readPivot 453 463 1 (-1) [] [0x1502fc0800738001]))) (.fork (.tip (readPivot 400 407 1 1 []
  [0x1040951c080834a020811c0010101d4002])) (.tip (readPivot 293 296 1 1 []
  [0x6e020811c2410104d003f02380020206b807e0470004040cd01040981c080818801f81120010100dc006,
  0xfc0951c08083])))) (.fork (.fork (.tip (readPivot 420 422 1 (-1) [] [0x1b02fc0800694001])) (.tip
  (readPivot 41 44 1 (-1) [] [0x7e04a8004041da0104095120808154020813054101024c003]))) (.fork (.tip
  (readPivot 370 376 1 1 [] [0x30408005dc001])) (.tip (readPivot 490 496 1 (-1) []
  [0x10408e00080840201f812a241010608002]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 409 525 1
  (-1) [] [])) (.tip (readPivot 173 176 1 (-1) []
  [0xd201f811200101057403f0260a820205c007e04a89040406700fc08e1208080b6020813038101010c006,
  0xfc0890008082]))) (.tip (readPivot 349 352 1 1 []
  [0x8204c09040420400fc08e12080833801f81120010102ec003]))) (.fork (.tip (readPivot 226 232 1 (-1) []
  [])) (.tip (readPivot 249 252 1 (-1) [] [0x1040981208082ee01f812a381010444002])))) (.fork (.fork
  (.tip (readPivot 19 22 1 (-1) []
  [0x41023800202092807e04480040401d00fc0951c080803001f8130381010014004])) (.tip (readPivot 305 356 1
  (-1) [] [0x1f811200101010c001]))) (.fork (.tip (readPivot 162 164 1 1 [] [0x1b0304080028c001]))
  (.tip (readPivot 358 364 1 1 [] [0x10408e00080830402081120010102e0002]))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.tip (readPivot 421 424 1 (-1) [] [])) (.tip (readPivot 302 354 1 1 []
  [0x3f0254702020ad008204709040414201040982a080826201f8112001010100004]))) (.tip (readPivot 372 378
  1 1 [] [0x1f81300010105dc001]))) (.fork (.tip (readPivot 375 380 1 1 [] [0x1f81120010101d4001]))
  (.tip (readPivot 183 185 1 1 [] [0x1b030408002e0001])))) (.fork (.fork (.tip (readPivot 269 279 1
  1 [] [0x3040800458001])) (.tip (readPivot 335 344 1 (-1) []
  [0xfc08e12080832001f811c0010105dc002]))) (.fork (.tip (readPivot 186 188 1 (-1) []
  [0x1b02fc08002ec001])) (.tip (readPivot 457 460 1 (-1) []
  [0x8204c15040418201040950008082ee01f811c001010574003]))))) (.fork (.fork (.fork (.fork (.tip
  (readPivot 516 519 1 (-1) [] [0x1f8130001010488001])) (.tip (readPivot 91 94 1 1 []
  [0x3801f811200101061403f02604820208500820470904040bb01040982a080810001f812a2410101d4006,
  0x10408e0008083]))) (.tip (readPivot 486 491 1 1 [] [0x15030408007a8001]))) (.fork (.tip
  (readPivot 48 51 1 1 [] [0xe030408000c8001])) (.tip (readPivot 55 58 1 (-1) []
  [0x1f811200101053003f02384820207f008204a8e04040aa00fc08e12080813001f81303810100c8005])))) (.fork
  (.fork (.tip (readPivot 408 410 1 1 [] [0x1b03040800664001])) (.tip (readPivot 215 218 1 (-1) []
  [0xfc09500080839c020813054101028c002]))) (.fork (.tip (readPivot 147 150 1 1 [] [])) (.tip
  (readPivot 321 323 1 (-1) [] [0x1b02fc0800508001])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 3 6 1 1 [] [0xe03040800014001])) (.tip (readPivot 152 155 1 1 []
  [0x20812a0010107a803f0238002020a1007e04a890404058010408e12080808001f8130541010098005]))) (.tip
  (readPivot 479 484 1 1 [] [0x7e0470004041f2010409812080834a01f812a00101046c003]))) (.fork (.tip
  (readPivot 426 499 1 1 [] [0x9030408007c8001])) (.tip (readPivot 437 443 1 1
  [0x20812a381010164001]
  [0x6e80410254c0e060414c00fc0951c08c0904080f000fc08e2a00181034003f0254702120010200c8005,
  0xe02fc080])))) (.fork (.fork (.tip (readPivot 117 126 1 (-1) []
  [0x10409500080835c01f812a24101020c002])) (.tip (readPivot 98 104 1 1 [] [0x90304080019c001])))
  (.fork (.tip (readPivot 435 440 1 1 [] [0x15030408006dc001])) (.tip (readPivot 205 211 1 1 []
  [0x410238002020a6008204a8e04040e200fc0980008081a001f813054101028c004]))))) (.fork (.fork (.fork
  (.fork (.tip (readPivot 46 56 1 1 [] [0xe030408000dc001])) (.tip (readPivot 471 482 1 (-1) []
  [0xda01f813054101077c03f0260482020b4807e04c09040415d01040981c080828a01f812a001010444006,
  0xfc08e0008083]))) (.tip (readPivot 63 65 1 (-1) [] [0x1b02fc0800100001]))) (.fork (.tip
  (readPivot 238 241 1 1 [] [0xe030408003c0001])) (.tip (readPivot 348 350 1 1 []
  [0x1b03040800574001])))) (.fork (.fork (.tip (readPivot 136 139 1 (-1) [0x20812a381010058001]
  [0xe03040800228041025470212001020038002])) (.tip (readPivot 324 326 1 1 [] [0x1b03040800514001])))
  (.fork (.tip (readPivot 224 230 1 (-1) [] [0x2fc0800394001])) (.tip (readPivot 417 480 1 (-1)
  [0x3f02544820203e8082040005001f812a001010050003]
  [0x608200100950304080077c03f02544821c0010206080410254c00060411100fc0892a0018102e0005,
  0x240c1])))))))))

end KnightMoveScan

end Knot
