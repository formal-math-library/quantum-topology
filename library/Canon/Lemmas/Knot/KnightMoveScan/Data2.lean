/-
Data of the scan of the diagram with 38 crossings, part 2.
-/
import Canon.Lemmas.Khovanov.ColourScan.Decode
import Canon.Lemmas.Knot.KnightMoveScan.Data1

/-!
# Data of the scan of the counterexample, part 2

Stages and steps of the scan of `Knot.knightMoveDiagram`, written as numbers: data of the
steps 13 to 15 and of the stages after them.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan KhovanovB.ColourCycle

set_option maxRecDepth 20000

/-- The step that scans crossing 13. -/
noncomputable def step13 : Step where
  points := [23, 26]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0xe346cb84])) (.tip ([0x1b346cb84]))) (.fork (.tip ([0x1b346cb84])) (.tip
    ([0x15346cb84])))) (.fork (.fork (.tip ([0x1b346cb84])) (.tip ([0x15346cb84]))) (.tip
    ([0x1b346cb84])))) (.fork (.fork (.fork (.tip ([0x1b346cb84])) (.tip ([0x15346cb84]))) (.fork
    (.tip ([0x18346cb84])) (.tip ([0x1b346cb84])))) (.fork (.fork (.tip ([0x1b346cb84])) (.tip
    ([0x9346cb84]))) (.tip ([0x1b346cb84]))))) (.fork (.fork (.fork (.fork (.tip ([0x1b346cb84]))
    (.tip ([0x1b346cb84]))) (.fork (.tip ([0x1b346cb84])) (.tip ([0x1b346cb84])))) (.fork (.fork
    (.tip ([0x9346cb84])) (.tip ([0x9346cb84]))) (.tip ([0x346cb84])))) (.fork (.fork (.fork (.tip
    ([0x18346cb84])) (.tip ([0x1b346cb84]))) (.fork (.tip ([0x1b346cb84])) (.tip ([0x15346cb84]))))
    (.fork (.fork (.tip ([0x15346cb84])) (.tip ([0x15346cb84]))) (.tip ([0x1b346cb84])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0xe346cb84])) (.tip ([0x1b346cb84]))) (.fork (.tip
    ([0x15346cb84])) (.tip ([0x1b346cb84])))) (.fork (.fork (.tip ([0x15346cb84])) (.tip
    ([0x1b346cb84]))) (.tip ([0xe346cb84])))) (.fork (.fork (.fork (.tip ([0xe346cb84])) (.tip
    ([0x15346cb84]))) (.fork (.tip ([0x15346cb84])) (.tip ([0x15346cb84])))) (.fork (.fork (.tip
    ([0x15346cb84])) (.tip ([0x9346cb84]))) (.tip ([0x1b346cb84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1b346cb84])) (.tip ([0x1b346cb84]))) (.fork (.tip ([0x15346cb84])) (.tip
    ([0x15346cb84])))) (.fork (.fork (.tip ([0x15346cb84])) (.tip ([0x15346cb84]))) (.tip
    ([0x1b346cb84])))) (.fork (.fork (.fork (.tip ([0x1b346cb84])) (.tip ([0x346cb84]))) (.fork
    (.tip ([0x18346cb84])) (.tip ([0x15346cb84])))) (.fork (.fork (.tip ([0x15346cb84])) (.tip
    ([0x15346cb84]))) (.tip ([0x1b346cb84]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1b346cb84])) (.tip ([0x1b346cb84]))) (.fork (.tip ([0x15346cb84])) (.tip ([0x1b346cb84]))))
    (.fork (.fork (.tip ([0x15346cb84])) (.tip ([0x15346cb84]))) (.tip ([0x15346cb84])))) (.fork
    (.fork (.fork (.tip ([0x18346cb84])) (.tip ([0x1b346cb84]))) (.fork (.tip ([0xe346cb84])) (.tip
    ([0x18346cb84])))) (.fork (.fork (.tip ([0x15346cb84])) (.tip ([0x1b346cb84]))) (.tip
    ([0x346cb84]))))) (.fork (.fork (.fork (.fork (.tip ([0x1b346cb84])) (.tip ([0xe346cb84])))
    (.fork (.tip ([0x15346cb84])) (.tip ([0x18346cb84])))) (.fork (.fork (.tip ([0x1b346cb84]))
    (.tip ([0x15346cb84]))) (.tip ([0x1b346cb84])))) (.fork (.fork (.fork (.tip ([0x15346cb84]))
    (.tip ([0x15346cb84]))) (.fork (.tip ([0x15346cb84])) (.tip ([0x1b346cb84])))) (.fork (.fork
    (.tip ([0x1b346cb84])) (.tip ([0x1b346cb84]))) (.tip ([0x15346cb84])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1b346cb84])) (.tip ([0x15346cb84]))) (.fork (.tip ([0x15346cb84])) (.tip
    ([0x15346cb84])))) (.fork (.fork (.tip ([0x1b346cb84])) (.tip ([0x15346cb84]))) (.tip
    ([0x1b346cb84])))) (.fork (.fork (.fork (.tip ([0x15346cb84])) (.tip ([0x15346cb84]))) (.fork
    (.tip ([0x346cb84])) (.tip ([0x18346cb84])))) (.fork (.fork (.tip ([0x1b346cb84])) (.tip
    ([0x1b346cb84]))) (.tip ([0x1b346cb84]))))) (.fork (.fork (.fork (.fork (.tip ([0x15346cb84]))
    (.tip ([0x15346cb84]))) (.fork (.tip ([0x1b346cb84])) (.tip ([0x15346cb84])))) (.fork (.fork
    (.tip ([0x9346cb84])) (.tip ([0x1b346cb84]))) (.tip ([0x15346cb84])))) (.fork (.fork (.fork
    (.tip ([0x9346cb84])) (.tip ([0x1b346cb84]))) (.fork (.tip ([0x346cb84])) (.tip
    ([0x18346cb84])))) (.fork (.fork (.tip ([0x1b346cb84])) (.tip ([0x15346cb84]))) (.tip
    ([0x15346cb84])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0xe346cb84]))
    (.tip ([0x1b346cb84]))) (.fork (.tip ([0x18346cb84])) (.tip ([0x15346cb84])))) (.fork (.fork
    (.tip ([0x15346cb84])) (.tip ([0x15346cb84]))) (.tip ([0x1b346cb84])))) (.fork (.fork (.fork
    (.tip ([0x1b346cb84])) (.tip ([0x15346cb84]))) (.fork (.tip ([0xe346cb84])) (.tip
    ([0x1b346cb84])))) (.fork (.fork (.tip ([0x1b346cb84])) (.tip ([0x9346cb84]))) (.tip
    ([0x1b346cb84]))))) (.fork (.fork (.fork (.fork (.tip ([0x18346cb84])) (.tip ([0x1b346cb84])))
    (.fork (.tip ([0x1b346cb84])) (.tip ([0x1b346cb84])))) (.fork (.fork (.tip ([0x9346cb84])) (.tip
    ([0x1b346cb84]))) (.tip ([0x346cb84])))) (.fork (.fork (.fork (.tip ([0x15346cb84])) (.tip
    ([0x15346cb84]))) (.fork (.tip ([0x15346cb84])) (.tip ([0x15346cb84])))) (.fork (.fork (.tip
    ([0x15346cb84])) (.tip ([0x15346cb84]))) (.tip ([0x15346cb84])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xe346cb84])) (.tip ([0x15346cb84]))) (.fork (.tip ([0x1b346cb84])) (.tip
    ([0x18346cb84])))) (.fork (.fork (.tip ([0x1b346cb84])) (.tip ([0x15346cb84]))) (.tip
    ([0xe346cb84])))) (.fork (.fork (.fork (.tip ([0x1b346cb84])) (.tip ([0x18346cb84]))) (.fork
    (.tip ([0x346cb84])) (.tip ([0x15346cb84])))) (.fork (.fork (.tip ([0x15346cb84])) (.tip
    ([0x9346cb84]))) (.tip ([0x15346cb84]))))) (.fork (.fork (.fork (.fork (.tip ([0x18346cb84]))
    (.tip ([0x1b346cb84]))) (.fork (.tip ([0x15346cb84])) (.tip ([0x15346cb84])))) (.fork (.fork
    (.tip ([0x15346cb84])) (.tip ([0x1b346cb84]))) (.tip ([0x18346cb84])))) (.fork (.fork (.fork
    (.tip ([0x9346cb84])) (.tip ([0x1b346cb84]))) (.fork (.tip ([0x15346cb84])) (.tip
    ([0x18346cb84])))) (.fork (.fork (.tip ([0x15346cb84])) (.tip ([0x18346cb84]))) (.tip
    ([0x18346cb84]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x15346cb84])) (.tip
    ([0x18346cb84]))) (.fork (.tip ([0x15346cb84])) (.tip ([0x15346cb84])))) (.fork (.fork (.tip
    ([0x15346cb84])) (.tip ([0x1b346cb84]))) (.tip ([0x15346cb84])))) (.fork (.fork (.fork (.tip
    ([0xe346cb84])) (.tip ([0x1b346cb84]))) (.fork (.tip ([0x1b346cb84])) (.tip ([0x1b346cb84]))))
    (.fork (.fork (.tip ([0x15346cb84])) (.tip ([0x15346cb84]))) (.tip ([0x346cb84]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x18346cb84])) (.tip ([0xe346cb84]))) (.fork (.tip ([0x18346cb84]))
    (.tip ([0x1b346cb84])))) (.fork (.fork (.tip ([0x1b346cb84])) (.tip ([0x15346cb84]))) (.tip
    ([0x15346cb84])))) (.fork (.fork (.fork (.tip ([0x1b346cb84])) (.tip ([0x346cb84]))) (.fork
    (.tip ([0x1b346cb84])) (.tip ([0x1b346cb84])))) (.fork (.fork (.tip ([0x15346cb84])) (.tip
    ([0x1b346cb84]))) (.tip ([0x1b346cb84])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x15346cb84])) (.tip ([0x15346cb84]))) (.fork (.tip ([0x15346cb84])) (.tip ([0x15346cb84]))))
    (.fork (.fork (.tip ([0x15346cb84])) (.tip ([0x9346cb84]))) (.tip ([0x15346cb84])))) (.fork
    (.fork (.fork (.tip ([0x1b346cb84])) (.tip ([0x1b346cb84]))) (.fork (.tip ([0x1b346cb84])) (.tip
    ([0x15346cb84])))) (.fork (.fork (.tip ([0x1b346cb84])) (.tip ([0x15346cb84]))) (.tip
    ([0x18346cb84]))))) (.fork (.fork (.fork (.fork (.tip ([0x15346cb84])) (.tip ([0x15346cb84])))
    (.fork (.tip ([0x1b346cb84])) (.tip ([0x15346cb84])))) (.fork (.fork (.tip ([0x9346cb84])) (.tip
    ([0x15346cb84]))) (.tip ([0x15346cb84])))) (.fork (.fork (.fork (.tip ([0x1b346cb84])) (.tip
    ([0x15346cb84]))) (.fork (.tip ([0x346cb84])) (.tip ([0x18346cb84])))) (.fork (.fork (.tip
    ([0x15346cb84])) (.tip ([0x15346cb84]))) (.tip ([0x15346cb84]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0xe3468b84])) (.tip ([0x1a3468b84]))) (.fork (.tip
    ([0x1a3468b84])) (.tip ([0x153468b84])))) (.fork (.fork (.tip ([0x1a3468b84])) (.tip
    ([0x153468b84]))) (.tip ([0x1a3468b84])))) (.fork (.fork (.fork (.tip ([0x1a3468b84])) (.tip
    ([0x153468b84]))) (.fork (.tip ([0x183468b84])) (.tip ([0x1a3468b84])))) (.fork (.fork (.tip
    ([0x1a3468b84])) (.tip ([0x93468b84]))) (.tip ([0x1a3468b84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1a3468b84])) (.tip ([0x1a3468b84]))) (.fork (.tip ([0x1a3468b84])) (.tip
    ([0x1a3468b84])))) (.fork (.fork (.tip ([0x93468b84])) (.tip ([0x93468b84]))) (.tip
    ([0x3468b84])))) (.fork (.fork (.fork (.tip ([0x183468b84])) (.tip ([0x1a3468b84]))) (.fork
    (.tip ([0x1a3468b84])) (.tip ([0x153468b84])))) (.fork (.fork (.tip ([0x153468b84])) (.tip
    ([0x153468b84]))) (.tip ([0x1a3468b84])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xe3468b84])) (.tip ([0x1a3468b84]))) (.fork (.tip ([0x153468b84])) (.tip ([0x1a3468b84]))))
    (.fork (.fork (.tip ([0x153468b84])) (.tip ([0x1a3468b84]))) (.tip ([0xe3468b84])))) (.fork
    (.fork (.fork (.tip ([0xe3468b84])) (.tip ([0x153468b84]))) (.fork (.tip ([0x153468b84])) (.tip
    ([0x153468b84])))) (.fork (.fork (.tip ([0x153468b84])) (.tip ([0x93468b84]))) (.tip
    ([0x1a3468b84]))))) (.fork (.fork (.fork (.fork (.tip ([0x1a3468b84])) (.tip ([0x1a3468b84])))
    (.fork (.tip ([0x153468b84])) (.tip ([0x153468b84])))) (.fork (.fork (.tip ([0x153468b84]))
    (.tip ([0x153468b84]))) (.tip ([0x1a3468b84])))) (.fork (.fork (.fork (.tip ([0x1a3468b84]))
    (.tip ([0x3468b84]))) (.fork (.tip ([0x183468b84])) (.tip ([0x153468b84])))) (.fork (.fork (.tip
    ([0x153468b84])) (.tip ([0x153468b84]))) (.tip ([0x1a3468b84]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1a3468b84])) (.tip ([0x1a3468b84]))) (.fork (.tip ([0x153468b84])) (.tip
    ([0x1a3468b84])))) (.fork (.fork (.tip ([0x153468b84])) (.tip ([0x153468b84]))) (.tip
    ([0x153468b84])))) (.fork (.fork (.fork (.tip ([0x183468b84])) (.tip ([0x1a3468b84]))) (.fork
    (.tip ([0xe3468b84])) (.tip ([0x183468b84])))) (.fork (.fork (.tip ([0x153468b84])) (.tip
    ([0x1a3468b84]))) (.tip ([0x3468b84]))))) (.fork (.fork (.fork (.fork (.tip ([0x1a3468b84]))
    (.tip ([0xe3468b84]))) (.fork (.tip ([0x153468b84])) (.tip ([0x183468b84])))) (.fork (.fork
    (.tip ([0x1a3468b84])) (.tip ([0x153468b84]))) (.tip ([0x1a3468b84])))) (.fork (.fork (.fork
    (.tip ([0x153468b84])) (.tip ([0x153468b84]))) (.fork (.tip ([0x153468b84])) (.tip
    ([0x1a3468b84])))) (.fork (.fork (.tip ([0x1a3468b84])) (.tip ([0x1a3468b84]))) (.tip
    ([0x153468b84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1a3468b84])) (.tip
    ([0x153468b84]))) (.fork (.tip ([0x153468b84])) (.tip ([0x153468b84])))) (.fork (.fork (.tip
    ([0x1a3468b84])) (.tip ([0x153468b84]))) (.tip ([0x1a3468b84])))) (.fork (.fork (.fork (.tip
    ([0x153468b84])) (.tip ([0x153468b84]))) (.fork (.tip ([0x3468b84])) (.tip ([0x183468b84]))))
    (.fork (.fork (.tip ([0x1a3468b84])) (.tip ([0x1a3468b84]))) (.tip ([0x1a3468b84]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x153468b84])) (.tip ([0x153468b84]))) (.fork (.tip
    ([0x1a3468b84])) (.tip ([0x153468b84])))) (.fork (.fork (.tip ([0x93468b84])) (.tip
    ([0x1a3468b84]))) (.tip ([0x153468b84])))) (.fork (.fork (.fork (.tip ([0x93468b84])) (.tip
    ([0x1a3468b84]))) (.fork (.tip ([0x3468b84])) (.tip ([0x183468b84])))) (.fork (.fork (.tip
    ([0x1a3468b84])) (.tip ([0x153468b84]))) (.tip ([0x153468b84])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0xe3468b84])) (.tip ([0x1a3468b84]))) (.fork (.tip
    ([0x183468b84])) (.tip ([0x153468b84])))) (.fork (.fork (.tip ([0x153468b84])) (.tip
    ([0x153468b84]))) (.tip ([0x1a3468b84])))) (.fork (.fork (.fork (.tip ([0x1a3468b84])) (.tip
    ([0x153468b84]))) (.fork (.tip ([0xe3468b84])) (.tip ([0x1a3468b84])))) (.fork (.fork (.tip
    ([0x1a3468b84])) (.tip ([0x93468b84]))) (.tip ([0x1a3468b84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x183468b84])) (.tip ([0x1a3468b84]))) (.fork (.tip ([0x1a3468b84])) (.tip
    ([0x1a3468b84])))) (.fork (.fork (.tip ([0x93468b84])) (.tip ([0x1a3468b84]))) (.tip
    ([0x3468b84])))) (.fork (.fork (.fork (.tip ([0x153468b84])) (.tip ([0x153468b84]))) (.fork
    (.tip ([0x153468b84])) (.tip ([0x153468b84])))) (.fork (.fork (.tip ([0x153468b84])) (.tip
    ([0x153468b84]))) (.tip ([0x153468b84])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xe3468b84])) (.tip ([0x153468b84]))) (.fork (.tip ([0x1a3468b84])) (.tip ([0x183468b84]))))
    (.fork (.fork (.tip ([0x1a3468b84])) (.tip ([0x153468b84]))) (.tip ([0xe3468b84])))) (.fork
    (.fork (.fork (.tip ([0x1a3468b84])) (.tip ([0x183468b84]))) (.fork (.tip ([0x3468b84])) (.tip
    ([0x153468b84])))) (.fork (.fork (.tip ([0x153468b84])) (.tip ([0x93468b84]))) (.tip
    ([0x153468b84]))))) (.fork (.fork (.fork (.fork (.tip ([0x183468b84])) (.tip ([0x1a3468b84])))
    (.fork (.tip ([0x153468b84])) (.tip ([0x153468b84])))) (.fork (.fork (.tip ([0x153468b84]))
    (.tip ([0x1a3468b84]))) (.tip ([0x183468b84])))) (.fork (.fork (.fork (.tip ([0x93468b84]))
    (.tip ([0x1a3468b84]))) (.fork (.tip ([0x153468b84])) (.tip ([0x183468b84])))) (.fork (.fork
    (.tip ([0x153468b84])) (.tip ([0x183468b84]))) (.tip ([0x183468b84]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x153468b84])) (.tip ([0x183468b84]))) (.fork (.tip
    ([0x153468b84])) (.tip ([0x153468b84])))) (.fork (.fork (.tip ([0x153468b84])) (.tip
    ([0x1a3468b84]))) (.tip ([0x153468b84])))) (.fork (.fork (.fork (.tip ([0xe3468b84])) (.tip
    ([0x1a3468b84]))) (.fork (.tip ([0x1a3468b84])) (.tip ([0x1a3468b84])))) (.fork (.fork (.tip
    ([0x153468b84])) (.tip ([0x153468b84]))) (.tip ([0x3468b84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x183468b84])) (.tip ([0xe3468b84]))) (.fork (.tip ([0x183468b84])) (.tip
    ([0x1a3468b84])))) (.fork (.fork (.tip ([0x1a3468b84])) (.tip ([0x153468b84]))) (.tip
    ([0x153468b84])))) (.fork (.fork (.fork (.tip ([0x1a3468b84])) (.tip ([0x3468b84]))) (.fork
    (.tip ([0x1a3468b84])) (.tip ([0x1a3468b84])))) (.fork (.fork (.tip ([0x153468b84])) (.tip
    ([0x1a3468b84]))) (.tip ([0x1a3468b84])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x153468b84])) (.tip ([0x153468b84]))) (.fork (.tip ([0x153468b84])) (.tip ([0x153468b84]))))
    (.fork (.fork (.tip ([0x153468b84])) (.tip ([0x93468b84]))) (.tip ([0x153468b84])))) (.fork
    (.fork (.fork (.tip ([0x1a3468b84])) (.tip ([0x1a3468b84]))) (.fork (.tip ([0x1a3468b84])) (.tip
    ([0x153468b84])))) (.fork (.fork (.tip ([0x1a3468b84])) (.tip ([0x153468b84]))) (.tip
    ([0x183468b84]))))) (.fork (.fork (.fork (.fork (.tip ([0x153468b84])) (.tip ([0x153468b84])))
    (.fork (.tip ([0x1a3468b84])) (.tip ([0x153468b84])))) (.fork (.fork (.tip ([0x93468b84])) (.tip
    ([0x153468b84]))) (.tip ([0x153468b84])))) (.fork (.fork (.fork (.tip ([0x1a3468b84])) (.tip
    ([0x153468b84]))) (.fork (.tip ([0x3468b84])) (.tip ([0x183468b84])))) (.fork (.fork (.tip
    ([0x153468b84])) (.tip ([0x153468b84]))) (.tip ([0x153468b84])))))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip
    301)) (.fork (.tip 151) (.tip 452))) (.fork (.fork (.tip 76) (.tip 379)) (.tip 225))) (.fork
    (.fork (.fork (.tip 37) (.tip 341)) (.fork (.tip 189) (.tip 489))) (.fork (.fork (.tip 113)
    (.tip 416)) (.tip 262)))) (.fork (.fork (.fork (.fork (.tip 18) (.tip 321)) (.fork (.tip 169)
    (.tip 470))) (.fork (.fork (.tip 95) (.tip 397)) (.tip 244))) (.fork (.fork (.fork (.tip 57)
    (.tip 360)) (.fork (.tip 207) (.tip 508))) (.fork (.fork (.tip 133) (.tip 434)) (.tip 282)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip 312)) (.fork (.tip 160) (.tip 461))) (.fork
    (.fork (.tip 85) (.tip 388)) (.tip 235))) (.fork (.fork (.fork (.tip 47) (.tip 351)) (.fork
    (.tip 198) (.tip 500))) (.fork (.fork (.tip 123) (.tip 425)) (.tip 272)))) (.fork (.fork (.fork
    (.fork (.tip 28) (.tip 331)) (.fork (.tip 179) (.tip 481))) (.fork (.fork (.tip 105) (.tip 406))
    (.tip 253))) (.fork (.fork (.fork (.tip 66) (.tip 369)) (.fork (.tip 217) (.tip 518))) (.fork
    (.fork (.tip 142) (.tip 444)) (.tip 292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 4)
    (.tip 307)) (.fork (.tip 156) (.tip 456))) (.fork (.fork (.tip 81) (.tip 383)) (.tip 231)))
    (.fork (.fork (.fork (.tip 43) (.tip 345)) (.fork (.tip 193) (.tip 495))) (.fork (.fork (.tip
    119) (.tip 420)) (.tip 268)))) (.fork (.fork (.fork (.fork (.tip 23) (.tip 327)) (.fork (.tip
    175) (.tip 476))) (.fork (.fork (.tip 99) (.tip 402)) (.tip 248))) (.fork (.fork (.fork (.tip
    61) (.tip 365)) (.fork (.tip 212) (.tip 512))) (.fork (.fork (.tip 137) (.tip 438)) (.tip
    287))))) (.fork (.fork (.fork (.fork (.fork (.tip 13) (.tip 317)) (.fork (.tip 165) (.tip 466)))
    (.fork (.fork (.tip 90) (.tip 393)) (.tip 239))) (.fork (.fork (.fork (.tip 52) (.tip 355))
    (.fork (.tip 202) (.tip 504))) (.fork (.fork (.tip 127) (.tip 429)) (.tip 277)))) (.fork (.fork
    (.fork (.fork (.tip 33) (.tip 337)) (.fork (.tip 183) (.tip 485))) (.fork (.fork (.tip 109)
    (.tip 411)) (.tip 258))) (.fork (.fork (.fork (.tip 71) (.tip 374)) (.fork (.tip 221) (.tip
    522))) (.fork (.fork (.tip 146) (.tip 448)) (.tip 297))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 2) (.tip 304)) (.fork (.tip 154) (.tip 454))) (.fork (.fork (.tip 79) (.tip
    381)) (.tip 228))) (.fork (.fork (.fork (.tip 40) (.tip 343)) (.fork (.tip 191) (.tip 492)))
    (.fork (.fork (.tip 116) (.tip 418)) (.tip 265)))) (.fork (.fork (.fork (.fork (.tip 21) (.tip
    324)) (.fork (.tip 172) (.tip 473))) (.fork (.fork (.tip 97) (.tip 399)) (.tip 246))) (.fork
    (.fork (.fork (.tip 59) (.tip 363)) (.fork (.tip 210) (.tip 510))) (.fork (.fork (.tip 135)
    (.tip 436)) (.tip 285))))) (.fork (.fork (.fork (.fork (.fork (.tip 11) (.tip 315)) (.fork (.tip
    162) (.tip 464))) (.fork (.fork (.tip 87) (.tip 391)) (.tip 237))) (.fork (.fork (.fork (.tip
    49) (.tip 353)) (.fork (.tip 200) (.tip 502))) (.fork (.fork (.tip 125) (.tip 427)) (.tip
    275)))) (.fork (.fork (.fork (.fork (.tip 31) (.tip 334)) (.fork (.tip 181) (.tip 483))) (.fork
    (.fork (.tip 107) (.tip 408)) (.tip 256))) (.fork (.fork (.fork (.tip 69) (.tip 371)) (.fork
    (.tip 219) (.tip 520))) (.fork (.fork (.tip 144) (.tip 446)) (.tip 295)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 7) (.tip 310)) (.fork (.tip 158) (.tip 459))) (.fork (.fork
    (.tip 83) (.tip 385)) (.tip 233))) (.fork (.fork (.fork (.tip 45) (.tip 348)) (.fork (.tip 195)
    (.tip 497))) (.fork (.fork (.tip 121) (.tip 423)) (.tip 270)))) (.fork (.fork (.fork (.fork
    (.tip 26) (.tip 329)) (.fork (.tip 177) (.tip 478))) (.fork (.fork (.tip 102) (.tip 404)) (.tip
    251))) (.fork (.fork (.fork (.tip 63) (.tip 367)) (.fork (.tip 214) (.tip 515))) (.fork (.fork
    (.tip 140) (.tip 441)) (.tip 289))))) (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 319))
    (.fork (.tip 167) (.tip 468))) (.fork (.fork (.tip 93) (.tip 395)) (.tip 242))) (.fork (.fork
    (.fork (.tip 54) (.tip 357)) (.fork (.tip 204) (.tip 506))) (.fork (.fork (.tip 130) (.tip 432))
    (.tip 280)))) (.fork (.fork (.fork (.fork (.tip 35) (.tip 339)) (.fork (.tip 186) (.tip 487)))
    (.fork (.fork (.tip 111) (.tip 414)) (.tip 260))) (.fork (.fork (.fork (.tip 73) (.tip 377))
    (.fork (.tip 223) (.tip 524))) (.fork (.fork (.tip 149) (.tip 450)) (.tip 299)))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1) (.tip 302)) (.fork (.tip 152) (.tip
    453))) (.fork (.fork (.tip 77) (.tip 380)) (.tip 226))) (.fork (.fork (.fork (.tip 38) (.tip
    342)) (.fork (.tip 190) (.tip 490))) (.fork (.fork (.tip 114) (.tip 417)) (.tip 263)))) (.fork
    (.fork (.fork (.fork (.tip 19) (.tip 322)) (.fork (.tip 170) (.tip 471))) (.fork (.fork (.tip
    96) (.tip 398)) (.tip 245))) (.fork (.fork (.fork (.tip 58) (.tip 361)) (.fork (.tip 208) (.tip
    509))) (.fork (.fork (.tip 134) (.tip 435)) (.tip 283))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 10) (.tip 313)) (.fork (.tip 161) (.tip 462))) (.fork (.fork (.tip 86) (.tip 389)) (.tip
    236))) (.fork (.fork (.fork (.tip 48) (.tip 352)) (.fork (.tip 199) (.tip 501))) (.fork (.fork
    (.tip 124) (.tip 426)) (.tip 273)))) (.fork (.fork (.fork (.fork (.tip 29) (.tip 332)) (.fork
    (.tip 180) (.tip 482))) (.fork (.fork (.tip 106) (.tip 407)) (.tip 254))) (.fork (.fork (.fork
    (.tip 67) (.tip 370)) (.fork (.tip 218) (.tip 519))) (.fork (.fork (.tip 143) (.tip 445)) (.tip
    293)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 5) (.tip 308)) (.fork (.tip 157) (.tip
    457))) (.fork (.fork (.tip 82) (.tip 384)) (.tip 232))) (.fork (.fork (.fork (.tip 44) (.tip
    346)) (.fork (.tip 194) (.tip 496))) (.fork (.fork (.tip 120) (.tip 421)) (.tip 269)))) (.fork
    (.fork (.fork (.fork (.tip 24) (.tip 328)) (.fork (.tip 176) (.tip 477))) (.fork (.fork (.tip
    100) (.tip 403)) (.tip 249))) (.fork (.fork (.fork (.tip 62) (.tip 366)) (.fork (.tip 213) (.tip
    513))) (.fork (.fork (.tip 138) (.tip 439)) (.tip 288))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 14) (.tip 318)) (.fork (.tip 166) (.tip 467))) (.fork (.fork (.tip 91) (.tip 394)) (.tip
    240))) (.fork (.fork (.fork (.tip 53) (.tip 356)) (.fork (.tip 203) (.tip 505))) (.fork (.fork
    (.tip 128) (.tip 430)) (.tip 278)))) (.fork (.fork (.fork (.fork (.tip 34) (.tip 338)) (.fork
    (.tip 184) (.tip 486))) (.fork (.fork (.tip 110) (.tip 412)) (.tip 259))) (.fork (.fork (.fork
    (.tip 72) (.tip 375)) (.fork (.tip 222) (.tip 523))) (.fork (.fork (.tip 147) (.tip 449)) (.tip
    298))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip 305)) (.fork (.tip
    155) (.tip 455))) (.fork (.fork (.tip 80) (.tip 382)) (.tip 229))) (.fork (.fork (.fork (.tip
    41) (.tip 344)) (.fork (.tip 192) (.tip 493))) (.fork (.fork (.tip 117) (.tip 419)) (.tip
    266)))) (.fork (.fork (.fork (.fork (.tip 22) (.tip 325)) (.fork (.tip 173) (.tip 474))) (.fork
    (.fork (.tip 98) (.tip 400)) (.tip 247))) (.fork (.fork (.fork (.tip 60) (.tip 364)) (.fork
    (.tip 211) (.tip 511))) (.fork (.fork (.tip 136) (.tip 437)) (.tip 286))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 12) (.tip 316)) (.fork (.tip 163) (.tip 465))) (.fork (.fork (.tip 88) (.tip
    392)) (.tip 238))) (.fork (.fork (.fork (.tip 50) (.tip 354)) (.fork (.tip 201) (.tip 503)))
    (.fork (.fork (.tip 126) (.tip 428)) (.tip 276)))) (.fork (.fork (.fork (.fork (.tip 32) (.tip
    335)) (.fork (.tip 182) (.tip 484))) (.fork (.fork (.tip 108) (.tip 409)) (.tip 257))) (.fork
    (.fork (.fork (.tip 70) (.tip 372)) (.fork (.tip 220) (.tip 521))) (.fork (.fork (.tip 145)
    (.tip 447)) (.tip 296)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 8) (.tip 311))
    (.fork (.tip 159) (.tip 460))) (.fork (.fork (.tip 84) (.tip 386)) (.tip 234))) (.fork (.fork
    (.fork (.tip 46) (.tip 349)) (.fork (.tip 196) (.tip 498))) (.fork (.fork (.tip 122) (.tip 424))
    (.tip 271)))) (.fork (.fork (.fork (.fork (.tip 27) (.tip 330)) (.fork (.tip 178) (.tip 479)))
    (.fork (.fork (.tip 103) (.tip 405)) (.tip 252))) (.fork (.fork (.fork (.tip 64) (.tip 368))
    (.fork (.tip 215) (.tip 516))) (.fork (.fork (.tip 141) (.tip 442)) (.tip 290))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 17) (.tip 320)) (.fork (.tip 168) (.tip 469))) (.fork (.fork (.tip
    94) (.tip 396)) (.tip 243))) (.fork (.fork (.fork (.tip 55) (.tip 358)) (.fork (.tip 205) (.tip
    507))) (.fork (.fork (.tip 131) (.tip 433)) (.tip 281)))) (.fork (.fork (.fork (.fork (.tip 36)
    (.tip 340)) (.fork (.tip 187) (.tip 488))) (.fork (.fork (.tip 112) (.tip 415)) (.tip 261)))
    (.fork (.fork (.fork (.tip 74) (.tip 378)) (.fork (.tip 224) (.tip 525))) (.fork (.fork (.tip
    150) (.tip 451)) (.tip 300))))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 0) (.tip 6976)) (.tip 3488)) (.fork (.tip 1744) (.tip 5200))) (.fork (.fork (.tip
    880) (.tip 4336)) (.fork (.tip 2608) (.tip 6080)))) (.fork (.fork (.fork (.tip 432) (.tip 3920))
    (.fork (.tip 2176) (.tip 5632))) (.fork (.fork (.tip 1296) (.tip 4752)) (.fork (.tip 3056) (.tip
    6513))))) (.fork (.fork (.fork (.fork (.tip 224) (.tip 3712)) (.fork (.tip 1952) (.tip 5424)))
    (.fork (.fork (.tip 1072) (.tip 4529)) (.fork (.tip 2832) (.tip 6304)))) (.fork (.fork (.fork
    (.tip 656) (.tip 4128)) (.fork (.tip 2384) (.tip 5856))) (.fork (.fork (.tip 1520) (.tip 4976))
    (.fork (.tip 3280) (.tip 6736)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 112) (.tip
    7072)) (.tip 3601)) (.fork (.tip 1840) (.tip 5296))) (.fork (.fork (.tip 976) (.tip 4432))
    (.fork (.tip 2720) (.tip 6208)))) (.fork (.fork (.fork (.tip 544) (.tip 4016)) (.fork (.tip
    2288) (.tip 5744))) (.fork (.fork (.tip 1393) (.tip 4864)) (.fork (.tip 3152) (.tip 6640)))))
    (.fork (.fork (.fork (.fork (.tip 336) (.tip 3808)) (.fork (.tip 2064) (.tip 5536))) (.fork
    (.fork (.tip 1200) (.tip 4656)) (.fork (.tip 2929) (.tip 6417)))) (.fork (.fork (.fork (.tip
    753) (.tip 4224)) (.fork (.tip 2512) (.tip 5969))) (.fork (.fork (.tip 1616) (.tip 5073)) (.fork
    (.tip 3392) (.tip 6848))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 64) (.tip
    7024)) (.tip 3552)) (.fork (.tip 1777) (.tip 5248))) (.fork (.fork (.tip 913) (.tip 4384))
    (.fork (.tip 2672) (.tip 6144)))) (.fork (.fork (.fork (.tip 496) (.tip 3968)) (.fork (.tip
    2225) (.tip 5696))) (.fork (.fork (.tip 1360) (.tip 4816)) (.fork (.tip 3104) (.tip 6576)))))
    (.fork (.fork (.fork (.fork (.tip 273) (.tip 3760)) (.fork (.tip 2001) (.tip 5472))) (.fork
    (.fork (.tip 1136) (.tip 4592)) (.fork (.tip 2880) (.tip 6368)))) (.fork (.fork (.fork (.tip
    704) (.tip 4176)) (.fork (.tip 2448) (.tip 5920))) (.fork (.fork (.tip 1568) (.tip 5040)) (.fork
    (.tip 3328) (.tip 6784)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 176) (.tip 7136))
    (.tip 3648)) (.fork (.tip 1888) (.tip 5360))) (.fork (.fork (.tip 1024) (.tip 4496)) (.fork
    (.tip 2784) (.tip 6256)))) (.fork (.fork (.fork (.tip 592) (.tip 4080)) (.fork (.tip 2336) (.tip
    5808))) (.fork (.fork (.tip 1456) (.tip 4912)) (.fork (.tip 3216) (.tip 6688))))) (.fork (.fork
    (.fork (.fork (.tip 384) (.tip 3857)) (.fork (.tip 2112) (.tip 5584))) (.fork (.fork (.tip 1233)
    (.tip 4704)) (.fork (.tip 2992) (.tip 6464)))) (.fork (.fork (.fork (.tip 816) (.tip 4272))
    (.fork (.tip 2545) (.tip 6016))) (.fork (.fork (.tip 1680) (.tip 5136)) (.fork (.tip 3440) (.tip
    6912)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 32) (.tip 6993))
    (.tip 3520)) (.fork (.tip 1760) (.tip 5232))) (.fork (.fork (.tip 896) (.tip 4368)) (.fork (.tip
    2640) (.tip 6112)))) (.fork (.fork (.fork (.tip 464) (.tip 3952)) (.fork (.tip 2208) (.tip
    5664))) (.fork (.fork (.tip 1328) (.tip 4784)) (.fork (.tip 3088) (.tip 6544))))) (.fork (.fork
    (.fork (.fork (.tip 256) (.tip 3729)) (.fork (.tip 1984) (.tip 5440))) (.fork (.fork (.tip 1104)
    (.tip 4560)) (.fork (.tip 2848) (.tip 6336)))) (.fork (.fork (.fork (.tip 688) (.tip 4145))
    (.fork (.tip 2416) (.tip 5888))) (.fork (.fork (.tip 1552) (.tip 5008)) (.fork (.tip 3296) (.tip
    6768)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 144) (.tip 7104)) (.tip 3632)) (.fork
    (.tip 1872) (.tip 5328))) (.fork (.fork (.tip 1008) (.tip 4464)) (.fork (.tip 2752) (.tip
    6225)))) (.fork (.fork (.fork (.tip 561) (.tip 4048)) (.fork (.tip 2320) (.tip 5776))) (.fork
    (.fork (.tip 1424) (.tip 4881)) (.fork (.tip 3184) (.tip 6672))))) (.fork (.fork (.fork (.fork
    (.tip 352) (.tip 3840)) (.fork (.tip 2080) (.tip 5553))) (.fork (.fork (.tip 1216) (.tip 4688))
    (.fork (.tip 2960) (.tip 6448)))) (.fork (.fork (.fork (.tip 784) (.tip 4241)) (.fork (.tip
    2528) (.tip 6000))) (.fork (.fork (.tip 1648) (.tip 5104)) (.fork (.tip 3409) (.tip 6880)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 81) (.tip 7040)) (.tip 3584)) (.fork
    (.tip 1808) (.tip 5265))) (.fork (.fork (.tip 944) (.tip 4401)) (.fork (.tip 2688) (.tip
    6176)))) (.fork (.fork (.fork (.tip 528) (.tip 3985)) (.fork (.tip 2256) (.tip 5713))) (.fork
    (.fork (.tip 1376) (.tip 4848)) (.fork (.tip 3121) (.tip 6608))))) (.fork (.fork (.fork (.fork
    (.tip 304) (.tip 3792)) (.fork (.tip 2032) (.tip 5504))) (.fork (.fork (.tip 1168) (.tip 4624))
    (.fork (.tip 2912) (.tip 6400)))) (.fork (.fork (.fork (.tip 736) (.tip 4192)) (.fork (.tip
    2480) (.tip 5952))) (.fork (.fork (.tip 1585) (.tip 5056)) (.fork (.tip 3360) (.tip 6816))))))
    (.fork (.fork (.fork (.fork (.fork (.tip 208) (.tip 3680)) (.fork (.tip 1920) (.tip 5392)))
    (.fork (.fork (.tip 1041) (.tip 4512)) (.fork (.tip 2801) (.tip 6288)))) (.fork (.fork (.fork
    (.tip 624) (.tip 4112)) (.fork (.tip 2353) (.tip 5840))) (.fork (.fork (.tip 1488) (.tip 4944))
    (.fork (.tip 3248) (.tip 6705))))) (.fork (.fork (.fork (.fork (.tip 401) (.tip 3888)) (.fork
    (.tip 2144) (.tip 5600))) (.fork (.fork (.tip 1264) (.tip 4721)) (.fork (.tip 3024) (.tip
    6496)))) (.fork (.fork (.fork (.tip 848) (.tip 4304)) (.fork (.tip 2576) (.tip 6048))) (.fork
    (.fork (.tip 1712) (.tip 5168)) (.fork (.tip 3472) (.tip 6944))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 6992)) (.tip 3504)) (.fork (.tip 1745)
    (.tip 5216))) (.fork (.fork (.tip 881) (.tip 4352)) (.fork (.tip 2624) (.tip 6096)))) (.fork
    (.fork (.fork (.tip 448) (.tip 3936)) (.fork (.tip 2192) (.tip 5648))) (.fork (.fork (.tip 1312)
    (.tip 4768)) (.fork (.tip 3072) (.tip 6528))))) (.fork (.fork (.fork (.fork (.tip 240) (.tip
    3728)) (.fork (.tip 1968) (.tip 5425))) (.fork (.fork (.tip 1088) (.tip 4544)) (.fork (.tip
    2833) (.tip 6320)))) (.fork (.fork (.fork (.tip 672) (.tip 4144)) (.fork (.tip 2400) (.tip
    5872))) (.fork (.fork (.tip 1536) (.tip 4992)) (.fork (.tip 3281) (.tip 6752)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 128) (.tip 7088)) (.tip 3616)) (.fork (.tip 1856) (.tip
    5312))) (.fork (.fork (.tip 992) (.tip 4448)) (.fork (.tip 2736) (.tip 6224)))) (.fork (.fork
    (.fork (.tip 560) (.tip 4032)) (.fork (.tip 2304) (.tip 5760))) (.fork (.fork (.tip 1408) (.tip
    4880)) (.fork (.tip 3168) (.tip 6656))))) (.fork (.fork (.fork (.fork (.tip 337) (.tip 3824))
    (.fork (.tip 2065) (.tip 5552))) (.fork (.fork (.tip 1201) (.tip 4672)) (.fork (.tip 2944) (.tip
    6432)))) (.fork (.fork (.fork (.tip 768) (.tip 4240)) (.fork (.tip 2513) (.tip 5984))) (.fork
    (.fork (.tip 1632) (.tip 5088)) (.fork (.tip 3408) (.tip 6864))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 80) (.tip 7025)) (.tip 3568)) (.fork (.tip 1792) (.tip 5264))) (.fork
    (.fork (.tip 928) (.tip 4400)) (.fork (.tip 2673) (.tip 6160)))) (.fork (.fork (.fork (.tip 512)
    (.tip 3984)) (.fork (.tip 2240) (.tip 5712))) (.fork (.fork (.tip 1361) (.tip 4832)) (.fork
    (.tip 3120) (.tip 6592))))) (.fork (.fork (.fork (.fork (.tip 288) (.tip 3776)) (.fork (.tip
    2016) (.tip 5488))) (.fork (.fork (.tip 1152) (.tip 4608)) (.fork (.tip 2896) (.tip 6384))))
    (.fork (.fork (.fork (.tip 720) (.tip 4177)) (.fork (.tip 2464) (.tip 5936))) (.fork (.fork
    (.tip 1584) (.tip 5041)) (.fork (.tip 3344) (.tip 6800)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 192) (.tip 7152)) (.tip 3664)) (.fork (.tip 1904) (.tip 5376))) (.fork (.fork (.tip
    1040) (.tip 4497)) (.fork (.tip 2800) (.tip 6272)))) (.fork (.fork (.fork (.tip 608) (.tip
    4096)) (.fork (.tip 2352) (.tip 5824))) (.fork (.fork (.tip 1472) (.tip 4928)) (.fork (.tip
    3232) (.tip 6704))))) (.fork (.fork (.fork (.fork (.tip 400) (.tip 3872)) (.fork (.tip 2128)
    (.tip 5585))) (.fork (.fork (.tip 1248) (.tip 4720)) (.fork (.tip 3008) (.tip 6480)))) (.fork
    (.fork (.fork (.tip 832) (.tip 4288)) (.fork (.tip 2560) (.tip 6032))) (.fork (.fork (.tip 1696)
    (.tip 5152)) (.fork (.tip 3456) (.tip 6928)))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 48) (.tip 7008)) (.tip 3536)) (.fork (.tip 1776) (.tip 5233))) (.fork (.fork
    (.tip 912) (.tip 4369)) (.fork (.tip 2656) (.tip 6128)))) (.fork (.fork (.fork (.tip 480) (.tip
    3953)) (.fork (.tip 2224) (.tip 5680))) (.fork (.fork (.tip 1344) (.tip 4800)) (.fork (.tip
    3089) (.tip 6560))))) (.fork (.fork (.fork (.fork (.tip 272) (.tip 3744)) (.fork (.tip 2000)
    (.tip 5456))) (.fork (.fork (.tip 1120) (.tip 4576)) (.fork (.tip 2864) (.tip 6352)))) (.fork
    (.fork (.fork (.tip 689) (.tip 4160)) (.fork (.tip 2432) (.tip 5904))) (.fork (.fork (.tip 1553)
    (.tip 5024)) (.fork (.tip 3312) (.tip 6769)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    160) (.tip 7120)) (.tip 3633)) (.fork (.tip 1873) (.tip 5344))) (.fork (.fork (.tip 1009) (.tip
    4480)) (.fork (.tip 2768) (.tip 6240)))) (.fork (.fork (.fork (.tip 576) (.tip 4064)) (.fork
    (.tip 2321) (.tip 5792))) (.fork (.fork (.tip 1440) (.tip 4896)) (.fork (.tip 3200) (.tip
    6673))))) (.fork (.fork (.fork (.fork (.tip 368) (.tip 3856)) (.fork (.tip 2096) (.tip 5568)))
    (.fork (.fork (.tip 1232) (.tip 4689)) (.fork (.tip 2976) (.tip 6449)))) (.fork (.fork (.fork
    (.tip 800) (.tip 4256)) (.fork (.tip 2544) (.tip 6001))) (.fork (.fork (.tip 1664) (.tip 5120))
    (.fork (.tip 3424) (.tip 6896))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 96)
    (.tip 7056)) (.tip 3600)) (.fork (.tip 1824) (.tip 5280))) (.fork (.fork (.tip 960) (.tip 4416))
    (.fork (.tip 2704) (.tip 6192)))) (.fork (.fork (.fork (.tip 529) (.tip 4000)) (.fork (.tip
    2272) (.tip 5728))) (.fork (.fork (.tip 1392) (.tip 4849)) (.fork (.tip 3136) (.tip 6624)))))
    (.fork (.fork (.fork (.fork (.tip 320) (.tip 3793)) (.fork (.tip 2048) (.tip 5520))) (.fork
    (.fork (.tip 1184) (.tip 4640)) (.fork (.tip 2928) (.tip 6416)))) (.fork (.fork (.fork (.tip
    752) (.tip 4208)) (.fork (.tip 2496) (.tip 5968))) (.fork (.fork (.tip 1600) (.tip 5072)) (.fork
    (.tip 3376) (.tip 6832)))))) (.fork (.fork (.fork (.fork (.fork (.tip 209) (.tip 3696)) (.fork
    (.tip 1936) (.tip 5408))) (.fork (.fork (.tip 1056) (.tip 4528)) (.fork (.tip 2816) (.tip
    6289)))) (.fork (.fork (.fork (.tip 640) (.tip 4113)) (.fork (.tip 2368) (.tip 5841))) (.fork
    (.fork (.tip 1504) (.tip 4960)) (.fork (.tip 3264) (.tip 6720))))) (.fork (.fork (.fork (.fork
    (.tip 416) (.tip 3904)) (.fork (.tip 2160) (.tip 5616))) (.fork (.fork (.tip 1280) (.tip 4736))
    (.fork (.tip 3040) (.tip 6512)))) (.fork (.fork (.fork (.tip 864) (.tip 4320)) (.fork (.tip
    2592) (.tip 6064))) (.fork (.fork (.tip 1728) (.tip 5184)) (.fork (.tip 3473) (.tip
    6960)))))))))) σ)
  numSlots := 526
  kept := Store.get step13Kept
  numPivots := 146
  pivot := Store.get step13Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 0) (.tip 687)) (.tip 345)) (.fork (.tip 174) (.tip 205))) (.fork (.fork (.tip 87)
    (.tip 441)) (.fork (.tip 37) (.tip 594)))) (.fork (.fork (.fork (.tip 236) (.tip 396)) (.fork
    (.tip 216) (.tip 552))) (.fork (.fork (.tip 403) (.tip 233)) (.fork (.tip 190) (.tip 383)))))
    (.fork (.fork (.fork (.fork (.tip 21) (.tip 372)) (.fork (.tip 195) (.tip 112))) (.fork (.fork
    (.tip 398) (.tip 224)) (.fork (.tip 271) (.tip 621)))) (.fork (.fork (.fork (.tip 130) (.tip
    148)) (.fork (.tip 425) (.tip 573))) (.fork (.fork (.tip 91) (.tip 307)) (.fork (.tip 193) (.tip
    353)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 68) (.tip 693)) (.tip 365)) (.fork
    (.tip 94) (.tip 164))) (.fork (.fork (.tip 241) (.tip 289)) (.fork (.tip 273) (.tip 343))))
    (.fork (.fork (.fork (.tip 51) (.tip 305)) (.fork (.tip 325) (.tip 11))) (.fork (.fork (.tip
    263) (.tip 409)) (.fork (.tip 137) (.tip 385))))) (.fork (.fork (.fork (.fork (.tip 127) (.tip
    381)) (.fork (.tip 406) (.tip 82))) (.fork (.fork (.tip 400) (.tip 251)) (.fork (.tip 182) (.tip
    350)))) (.fork (.fork (.fork (.tip 47) (.tip 426)) (.fork (.tip 252) (.tip 167))) (.fork (.fork
    (.tip 159) (.tip 161)) (.fork (.tip 336) (.tip 672))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 6) (.tip 34)) (.tip 354)) (.fork (.tip 17) (.tip 516))) (.fork (.fork (.tip
    50) (.tip 286)) (.fork (.tip 268) (.tip 606)))) (.fork (.fork (.fork (.tip 48) (.tip 402))
    (.fork (.tip 185) (.tip 64))) (.fork (.fork (.tip 265) (.tip 281)) (.fork (.tip 309) (.tip
    215))))) (.fork (.fork (.fork (.fork (.tip 5) (.tip 77)) (.fork (.tip 176) (.tip 540))) (.fork
    (.fork (.tip 295) (.tip 465)) (.fork (.tip 288) (.tip 627)))) (.fork (.fork (.fork (.tip 66)
    (.tip 196)) (.fork (.tip 243) (.tip 579))) (.fork (.fork (.tip 153) (.tip 202)) (.fork (.tip
    330) (.tip 666)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 43) (.tip 699)) (.tip 366))
    (.fork (.tip 189) (.tip 197))) (.fork (.fork (.tip 102) (.tip 436)) (.fork (.tip 301) (.tip
    347)))) (.fork (.fork (.fork (.tip 257) (.tip 417)) (.fork (.tip 231) (.tip 31))) (.fork (.fork
    (.tip 173) (.tip 377)) (.fork (.tip 55) (.tip 657))))) (.fork (.fork (.fork (.fork (.tip 36)
    (.tip 80)) (.fork (.tip 210) (.tip 19))) (.fork (.fork (.tip 416) (.tip 334)) (.fork (.tip 245)
    (.tip 636)))) (.fork (.fork (.fork (.tip 78) (.tip 332)) (.fork (.tip 155) (.tip 588))) (.fork
    (.fork (.tip 230) (.tip 107)) (.fork (.tip 329) (.tip 678)))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 3) (.tip 122)) (.tip 348)) (.fork (.tip 16) (.tip 163)))
    (.fork (.fork (.tip 49) (.tip 247)) (.fork (.tip 97) (.tip 600)))) (.fork (.fork (.fork (.tip
    316) (.tip 399)) (.fork (.tip 184) (.tip 555))) (.fork (.fork (.tip 262) (.tip 395)) (.fork
    (.tip 136) (.tip 431))))) (.fork (.fork (.fork (.fork (.tip 24) (.tip 104)) (.fork (.tip 198)
    (.tip 534))) (.fork (.fork (.tip 260) (.tip 459)) (.fork (.tip 285) (.tip 624)))) (.fork (.fork
    (.fork (.tip 169) (.tip 149)) (.fork (.tip 422) (.tip 576))) (.fork (.fork (.tip 229) (.tip
    160)) (.fork (.tip 327) (.tip 13)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 25) (.tip
    696)) (.tip 363)) (.fork (.tip 133) (.tip 110))) (.fork (.fork (.tip 397) (.tip 223)) (.fork
    (.tip 279) (.tip 344)))) (.fork (.fork (.fork (.tip 53) (.tip 411)) (.fork (.tip 421) (.tip
    118))) (.fork (.fork (.tip 266) (.tip 410)) (.fork (.tip 140) (.tip 352))))) (.fork (.fork
    (.fork (.fork (.tip 33) (.tip 79)) (.fork (.tip 207) (.tip 83))) (.fork (.fork (.tip 415) (.tip
    253)) (.fork (.tip 275) (.tip 433)))) (.fork (.fork (.fork (.tip 323) (.tip 284)) (.fork (.tip
    154) (.tip 412))) (.fork (.fork (.tip 165) (.tip 203)) (.fork (.tip 221) (.tip 675))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 23) (.tip 690)) (.tip 364)) (.fork (.tip 28)
    (.tip 206))) (.fork (.fork (.tip 96) (.tip 287)) (.fork (.tip 270) (.tip 609)))) (.fork (.fork
    (.fork (.tip 388) (.tip 38)) (.fork (.tip 187) (.tip 65))) (.fork (.fork (.tip 135) (.tip 376))
    (.fork (.tip 191) (.tip 226))))) (.fork (.fork (.fork (.fork (.tip 89) (.tip 61)) (.fork (.tip
    179) (.tip 546))) (.fork (.fork (.tip 117) (.tip 437)) (.fork (.tip 291) (.tip 630)))) (.fork
    (.fork (.fork (.tip 69) (.tip 423)) (.fork (.tip 249) (.tip 582))) (.fork (.fork (.tip 92) (.tip
    498)) (.fork (.tip 333) (.tip 669)))))) (.fork (.fork (.fork (.fork (.fork (.tip 124) (.tip
    369)) (.fork (.tip 192) (.tip 151))) (.fork (.fork (.tip 242) (.tip 453)) (.fork (.tip 302)
    (.tip 292)))) (.fork (.fork (.fork (.tip 46) (.tip 394)) (.fork (.tip 326) (.tip 1))) (.fork
    (.fork (.tip 355) (.tip 380)) (.fork (.tip 142) (.tip 386))))) (.fork (.fork (.fork (.fork (.tip
    26) (.tip 62)) (.fork (.tip 213) (.tip 549))) (.fork (.fork (.tip 419) (.tip 335)) (.fork (.tip
    277) (.tip 639)))) (.fork (.fork (.fork (.tip 84) (.tip 435)) (.fork (.tip 401) (.tip 591)))
    (.fork (.fork (.tip 71) (.tip 337)) (.fork (.tip 361) (.tip 681))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 4) (.tip 85)) (.tip 362)) (.fork (.tip 74) (.tip
    513))) (.fork (.fork (.tip 239) (.tip 370)) (.fork (.tip 264) (.tip 597)))) (.fork (.fork (.fork
    (.tip 42) (.tip 7)) (.fork (.tip 219) (.tip 382))) (.fork (.fork (.tip 129) (.tip 477)) (.fork
    (.tip 306) (.tip 642))))) (.fork (.fork (.fork (.fork (.tip 125) (.tip 76)) (.fork (.tip 175)
    (.tip 152))) (.fork (.fork (.tip 108) (.tip 456)) (.fork (.tip 158) (.tip 293)))) (.fork (.fork
    (.fork (.tip 63) (.tip 280)) (.fork (.tip 237) (.tip 2))) (.fork (.fork (.tip 150) (.tip 492))
    (.fork (.tip 143) (.tip 663)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 12) (.tip 86))
    (.tip 100)) (.fork (.tip 186) (.tip 522))) (.fork (.fork (.tip 391) (.tip 447)) (.fork (.tip
    276) (.tip 346)))) (.fork (.fork (.fork (.tip 256) (.tip 408)) (.fork (.tip 228) (.tip 564)))
    (.fork (.fork (.tip 138) (.tip 379)) (.fork (.tip 315) (.tip 654))))) (.fork (.fork (.fork
    (.fork (.tip 29) (.tip 384)) (.fork (.tip 317) (.tip 40))) (.fork (.fork (.tip 296) (.tip 373))
    (.fork (.tip 294) (.tip 633)))) (.fork (.fork (.fork (.tip 72) (.tip 331)) (.fork (.tip 299)
    (.tip 585))) (.fork (.fork (.tip 162) (.tip 501)) (.fork (.tip 328) (.tip 248))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 67) (.tip 218)) (.tip 357)) (.fork (.tip 180)
    (.tip 109))) (.fork (.fork (.tip 93) (.tip 199)) (.fork (.tip 98) (.tip 208)))) (.fork (.fork
    (.fork (.tip 319) (.tip 304)) (.fork (.tip 222) (.tip 10))) (.fork (.fork (.tip 404) (.tip 427))
    (.fork (.tip 139) (.tip 648))))) (.fork (.fork (.fork (.fork (.tip 27) (.tip 378)) (.fork (.tip
    201) (.tip 543))) (.fork (.fork (.tip 114) (.tip 468)) (.fork (.tip 272) (.tip 349)))) (.fork
    (.fork (.fork (.tip 170) (.tip 56)) (.fork (.tip 246) (.tip 310))) (.fork (.fork (.tip 70) (.tip
    308)) (.fork (.tip 145) (.tip 314)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 18)
    (.tip 41)) (.tip 58)) (.fork (.tip 134) (.tip 528))) (.fork (.fork (.tip 259) (.tip 290)) (.fork
    (.tip 358) (.tip 618)))) (.fork (.fork (.fork (.tip 57) (.tip 367)) (.fork (.tip 424) (.tip
    570))) (.fork (.fork (.tip 144) (.tip 486)) (.fork (.tip 321) (.tip 313))))) (.fork (.fork
    (.fork (.fork (.tip 235) (.tip 390)) (.fork (.tip 389) (.tip 116))) (.fork (.fork (.tip 123)
    (.tip 232)) (.fork (.tip 300) (.tip 434)))) (.fork (.fork (.fork (.tip 81) (.tip 432)) (.fork
    (.tip 258) (.tip 413))) (.fork (.fork (.tip 171) (.tip 507)) (.fork (.tip 342) (.tip 121))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 22) (.tip 217)) (.tip 351)) (.fork
    (.tip 177) (.tip 338))) (.fork (.fork (.tip 90) (.tip 371)) (.fork (.tip 267) (.tip 603))))
    (.fork (.fork (.fork (.tip 45) (.tip 8)) (.fork (.tip 244) (.tip 558))) (.fork (.fork (.tip 132)
    (.tip 480)) (.fork (.tip 278) (.tip 645))))) (.fork (.fork (.fork (.fork (.tip 88) (.tip 375))
    (.fork (.tip 178) (.tip 537))) (.fork (.fork (.tip 111) (.tip 462)) (.fork (.tip 359) (.tip
    211)))) (.fork (.fork (.fork (.tip 131) (.tip 420)) (.fork (.tip 240) (.tip 166))) (.fork (.fork
    (.tip 356) (.tip 495)) (.fork (.tip 194) (.tip 119)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 15) (.tip 254)) (.tip 101)) (.fork (.tip 95) (.tip 525))) (.fork (.fork (.tip 392)
    (.tip 450)) (.fork (.tip 157) (.tip 615)))) (.fork (.fork (.fork (.tip 54) (.tip 414)) (.fork
    (.tip 188) (.tip 567))) (.fork (.fork (.tip 141) (.tip 483)) (.fork (.tip 318) (.tip 227)))))
    (.fork (.fork (.fork (.fork (.tip 128) (.tip 387)) (.fork (.tip 407) (.tip 115))) (.fork (.fork
    (.tip 418) (.tip 374)) (.fork (.tip 297) (.tip 212)))) (.fork (.fork (.fork (.tip 75) (.tip
    429)) (.fork (.tip 255) (.tip 311))) (.fork (.fork (.tip 168) (.tip 504)) (.fork (.tip 339)
    (.tip 200))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip 35)) (.tip
    360)) (.fork (.tip 183) (.tip 519))) (.fork (.fork (.tip 99) (.tip 444)) (.fork (.tip 269) (.tip
    612)))) (.fork (.fork (.fork (.tip 320) (.tip 405)) (.fork (.tip 225) (.tip 561))) (.fork (.fork
    (.tip 172) (.tip 428)) (.fork (.tip 312) (.tip 651))))) (.fork (.fork (.fork (.fork (.tip 30)
    (.tip 59)) (.fork (.tip 204) (.tip 113))) (.fork (.fork (.tip 120) (.tip 471)) (.fork (.tip 274)
    (.tip 430)))) (.fork (.fork (.fork (.tip 322) (.tip 283)) (.fork (.tip 298) (.tip 340))) (.fork
    (.fork (.tip 156) (.tip 106)) (.fork (.tip 220) (.tip 14)))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 44) (.tip 103)) (.fork (.tip 52) (.tip 531))) (.fork (.fork (.tip 105) (.tip 250))
    (.fork (.tip 282) (.tip 209)))) (.fork (.fork (.fork (.tip 60) (.tip 368)) (.fork (.tip 234)
    (.tip 32))) (.fork (.fork (.tip 147) (.tip 489)) (.fork (.tip 324) (.tip 660))))) (.fork (.fork
    (.fork (.fork (.tip 39) (.tip 393)) (.fork (.tip 181) (.tip 20))) (.fork (.fork (.tip 126) (.tip
    474)) (.fork (.tip 303) (.tip 214)))) (.fork (.fork (.fork (.tip 238) (.tip 438)) (.fork (.tip
    261) (.tip 341))) (.fork (.fork (.tip 73) (.tip 510)) (.fork (.tip 146) (.tip 684)))))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x1736ccd46309cbaf2a687211270010])) (.tip ([0x1736ccd463068baf2a70721129c010]))) (.fork
    (.tip ([0x1736ccd463068baf2a9c71c1284010])) (.tip ([0x1736ccd463070b9a2a9c72112bc010])))) (.fork
    (.fork (.tip ([0x1736ccd1c3068baf2a9c7461284010])) (.tip ([0x1736ccd1c30bcb9a2a9c7211318010])))
    (.tip ([0x1736ccd463068ba72abc7211270010])))) (.fork (.fork (.fork (.tip
    ([0x1736ccd2f3068bc62a9c71c1284010])) (.tip ([0x1736ccd4630bcb9a2a70721129c010]))) (.fork (.tip
    ([0x1736ccd1a3118b9c2a9c72f1284010])) (.tip ([0x1736ccd463068ba12a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x1736ccd463068baf2a9c71c1284010])) (.tip ([0x1736ccd463070ba12abc71a129c010])))
    (.tip ([0x1736ccd463068baf2a9c71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1736ccd463068baf2a9c7211270010])) (.tip ([0x1736ccd463068baf2a8471c129c010]))) (.fork (.tip
    ([0x1736ccd463068b9c2abc7271284010])) (.tip ([0x1736ccd213068bc62abc71c129c010])))) (.fork
    (.fork (.tip ([0x1736ccd463070ba72abc71a1284010])) (.tip ([0x1736ccd1c3118baf2a8471a129c010])))
    (.tip ([0x1736ccd463084baf2a9c71c1268010])))) (.fork (.fork (.fork (.tip
    ([0x1736ccd1a3118baf2a707271284010])) (.tip ([0x1736ccd1c3068bc62abc721129c010]))) (.fork (.tip
    ([0x1736ccd1c3068baf2a9c7211318010])) (.tip ([0x1736ccd463084b9a2abc71c129c010])))) (.fork
    (.fork (.tip ([0x1736ccd46309cb9a2abc7211270010])) (.tip ([0x1736ccd463070b9a2abc721129c010])))
    (.tip ([0x1736ccd463068ba72abc71c1284010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1736ccd46309cbaf2a6871c1284010])) (.tip ([0x1736ccd463068baf2a8471c129c010]))) (.fork (.tip
    ([0x1736ccd2f3118b9a2a9c7211270010])) (.tip ([0x1736ccd463068b9c2a9c72112bc010])))) (.fork
    (.fork (.tip ([0x1736ccd1c3118b9a2a9c72f1284010])) (.tip ([0x1736ccd1c3068bc62a9c72112bc010])))
    (.tip ([0x1736ccd463084baf2a6871c129c010])))) (.fork (.fork (.fork (.tip
    ([0x1736ccd1c3118baf2a687271284010])) (.tip ([0x1736ccd1c3118b9a2abc721129c010]))) (.fork (.tip
    ([0x1736ccd1c30bcb9a2b18721129c010])) (.tip ([0x1736ccd213118b9a2a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x1736ccd4630bcb9a2a9c71c1284010])) (.tip ([0x1736ccd463070ba12a9c71a12bc010])))
    (.tip ([0x1736ccd213068ba72abc71c1318010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1736ccd463068baf2a9c71c1284010])) (.tip ([0x1736ccd463068baf2a70721129c010]))) (.fork (.tip
    ([0x1736ccd463070b9a2abc7271284010])) (.tip ([0x1736ccd213118b9a2abc71c129c010])))) (.fork
    (.fork (.tip ([0x1736ccd46309cb9a2abc71c1284010])) (.tip ([0x1736ccd1c30bcb9a2a84746129c010])))
    (.tip ([0x1736ccd463068baf2a9c71c1284010])))) (.fork (.fork (.fork (.tip
    ([0x1736ccd2f3068bc62a707271284010])) (.tip ([0x1736ccd1c3118baf2a9c7211268010]))) (.fork (.tip
    ([0x1736ccd1a3118baf2a9c7211270010])) (.tip ([0x1736ccd213118b9a2abc71c129c010])))) (.fork
    (.fork (.tip ([0x1736ccd46309cb9a2abc71c1284010])) (.tip ([0x1736ccd1c3118b9a2abc721129c010])))
    (.tip ([0x1736ccd463068baf2a70721129c010]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1736ccd273068baf2b187211270010])) (.tip ([0x1736ccd463068baf2a8471c129c010]))) (.fork (.tip
    ([0x1736ccd2f3118b9a2a9c71c1284010])) (.tip ([0x1736ccd1c3068bc62a9c72112bc010])))) (.fork
    (.fork (.tip ([0x1736ccd1c30bcb9a2a9c7461284010])) (.tip ([0x1736ccd1c3118b9a2a9c72112bc010])))
    (.tip ([0x1736ccd46309cb9a2abc7211270010])))) (.fork (.fork (.fork (.tip
    ([0x1736ccd1a3118ba72abc71c1284010])) (.tip ([0x1736ccd463068b9c2abc721129c010]))) (.fork (.tip
    ([0x1736ccd1c3118baf2a68721129c010])) (.tip ([0x1736ccd1a3118ba12a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x1736ccd463070b9a2a9c72f1284010])) (.tip ([0x1736ccd1c3068ba12abc746129c010])))
    (.tip ([0x1736ccd463084ba72abc71c1268010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1736ccd463068ba72abc7211270010])) (.tip ([0x1736ccd463070baf2a68721129c010]))) (.fork (.tip
    ([0x1736ccd1c3118b9a2abc7271284010])) (.tip ([0x1736ccd1a3118ba12abc71c129c010])))) (.fork
    (.fork (.tip ([0x1736ccd463068ba72abc71c1284010])) (.tip ([0x1736ccd463070b9a2a8472f129c010])))
    (.tip ([0x1736ccd213068baf2a9c71c1318010])))) (.fork (.fork (.fork (.tip
    ([0x1736ccd2f3118b9a2a707271284010])) (.tip ([0x1736ccd1c3118b9a2abc721129c010]))) (.fork (.tip
    ([0x1736ccd1c30bcb9a2a9c7211318010])) (.tip ([0x1736ccd463068ba12abc71c129c010])))) (.fork
    (.fork (.tip ([0x1736ccd273068bc62abc7211270010])) (.tip ([0x1736ccd463068b9c2abc721129c010])))
    (.tip ([0x1736ccd273118b9a2abc71c1284010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1736ccd273068baf2b1871c1284010])) (.tip ([0x1736ccd4630bcb9a2a8471c129c010]))) (.fork (.tip
    ([0x1736ccd463070b9a2abc7271284010])) (.tip ([0x1736ccd463084b9a2abc71c129c010])))) (.fork
    (.fork (.tip ([0x1736ccd1c3068bc62a9c72f1284010])) (.tip ([0x1736ccd1c3118b9a2a9c72112bc010])))
    (.tip ([0x1736ccd213068baf2b1871c129c010])))) (.fork (.fork (.fork (.tip
    ([0x1736ccd1c30bcb9a2b187271284010])) (.tip ([0x1736ccd2f3118b9a2a70721129c010]))) (.fork (.tip
    ([0x1736ccd1c3118baf2a9c7211268010])) (.tip ([0x1736ccd1a3118baf2a8471c129c010])))) (.fork
    (.fork (.tip ([0x1736ccd463068b9c2a9c72f1284010])) (.tip ([0x1736ccd1c3068ba12a9c74612bc010])))
    (.tip ([0x1736ccd463068ba72abc71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1736ccd4630bcb9a2a9c71c1284010])) (.tip ([0x1736ccd463070b9a2abc721129c010]))) (.fork (.tip
    ([0x1736ccd463068b9c2abc7271284010])) (.tip ([0x1736ccd463084b9a2a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x1736ccd463070baf2a9c71a1284010])) (.tip ([0x1736ccd1c3068bc62a8472f129c010])))
    (.tip ([0x1736ccd4630bcb9a2a9c71c1284010])))) (.fork (.fork (.fork (.tip
    ([0x1736ccd1c3118baf2a9c71a1284010])) (.tip ([0x1736ccd1c3068baf2a9c7211318010]))) (.fork (.tip
    ([0x1736ccd463070ba72abc7211268010])) (.tip ([0x1736ccd1a3118b9c2abc721129c010])))) (.fork
    (.fork (.tip ([0x1736ccd273068bc62abc71c1284010])) (.tip ([0x1736ccd463070b9a2abc721129c010])))
    (.tip ([0x1736ccd4630bcb9a2a70721129c010])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1736ccd273118baf2a687211270010])) (.tip ([0x1736ccd2f3068bc62a70721129c010])))
    (.fork (.tip ([0x1736ccd1a3118baf2a9c71c1284010])) (.tip ([0x1736ccd1c3118b9a2a9c72112bc010]))))
    (.fork (.fork (.tip ([0x1736ccd4630bcb9a2a9c71c1284010])) (.tip
    ([0x1736ccd463070b9a2a9c72112bc010]))) (.tip ([0x1736ccd1c3068ba72abc7211318010])))) (.fork
    (.fork (.fork (.tip ([0x1736ccd463068ba72abc71c1284010])) (.tip
    ([0x1736ccd1c30bcb9a2b18721129c010]))) (.fork (.tip ([0x1736ccd463070baf2a68721129c010])) (.tip
    ([0x1736ccd213068bc62a9c71c12bc010])))) (.fork (.fork (.tip
    ([0x1736ccd1c3068baf2a9c7461284010])) (.tip ([0x1736ccd1c3118ba12abc71a129c010]))) (.tip
    ([0x1736ccd2f3068bc62a9c71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1736ccd1a3118baf2a9c7211270010])) (.tip ([0x1736ccd2f3068bc62a8471c129c010]))) (.fork (.tip
    ([0x1736ccd1c3068bc62abc7271284010])) (.tip ([0x1736ccd463068ba12abc71c129c010])))) (.fork
    (.fork (.tip ([0x1736ccd1c3118ba72abc71a1284010])) (.tip ([0x1736ccd1c3068baf2a84746129c010])))
    (.tip ([0x1736ccd213118baf2a9c71c1268010])))) (.fork (.fork (.fork (.tip
    ([0x1736ccd4630bcb9a2a707271284010])) (.tip ([0x1736ccd463070b9a2abc721129c010]))) (.fork (.tip
    ([0x1736ccd4630bcb9a2a9c7211270010])) (.tip ([0x1736ccd213118b9a2abc71c129c010])))) (.fork
    (.fork (.tip ([0x1736ccd273118b9a2abc7211270010])) (.tip ([0x1736ccd1c3118b9a2abc721129c010])))
    (.tip ([0x1736ccd46309cb9a2abc71c1284010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1736ccd273118baf2a6871c1284010])) (.tip ([0x1736ccd4630bcb9a2a8471c129c010]))) (.fork (.tip
    ([0x1736ccd2f3068bc62a9c7211270010])) (.tip ([0x1736ccd1a3118b9c2a9c72112bc010])))) (.fork
    (.fork (.tip ([0x1736ccd463068b9c2a9c72f1284010])) (.tip ([0x1736ccd463070b9a2a9c72112bc010])))
    (.tip ([0x1736ccd213118baf2a6871c129c010])))) (.fork (.fork (.fork (.tip
    ([0x1736ccd1c3068baf2b187271284010])) (.tip ([0x1736ccd1a3118baf2a70721129c010]))) (.fork (.tip
    ([0x1736ccd463070baf2a9c7211268010])) (.tip ([0x1736ccd463084b9a2a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x1736ccd1c30bcb9a2a9c7461284010])) (.tip ([0x1736ccd1c3118ba12a9c71a12bc010])))
    (.tip ([0x1736ccd21309cb9a2abc71c1318010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1736ccd1a3118baf2a9c71c1284010])) (.tip ([0x1736ccd1c3068baf2b18721129c010]))) (.fork (.tip
    ([0x1736ccd1c3118b9a2abc7271284010])) (.tip ([0x1736ccd463084b9a2abc71c129c010])))) (.fork
    (.fork (.tip ([0x1736ccd1c309cb9a2abc7461284010])) (.tip ([0x1736ccd463068b9c2a8472f129c010])))
    (.tip ([0x1736ccd1a3118baf2a9c71c1284010])))) (.fork (.fork (.fork (.tip
    ([0x1736ccd463070baf2a9c71a1284010])) (.tip ([0x1736ccd463068baf2a9c7211270010]))) (.fork (.tip
    ([0x1736ccd2f3118b9a2a9c7211270010])) (.tip ([0x1736ccd1a3118ba12abc71c129c010])))) (.fork
    (.fork (.tip ([0x1736ccd273118b9a2abc71c1284010])) (.tip ([0x1736ccd1a3118b9c2abc721129c010])))
    (.tip ([0x1736ccd1a3118baf2a70721129c010]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1736ccd2730bcb9a2b187211270010])) (.tip ([0x1736ccd1a3118baf2a8471c129c010]))) (.fork (.tip
    ([0x1736ccd4630bcb9a2a9c7211270010])) (.tip ([0x1736ccd1c3118b9a2a9c72112bc010])))) (.fork
    (.fork (.tip ([0x1736ccd463070b9a2a9c72f1284010])) (.tip ([0x1736ccd463068b9c2a9c72112bc010])))
    (.tip ([0x1736ccd1c309cb9a2abc7211318010])))) (.fork (.fork (.fork (.tip
    ([0x1736ccd463070baf2a687271284010])) (.tip ([0x1736ccd1c3068bc62abc721129c010]))) (.fork (.tip
    ([0x1736ccd1c3068baf2b18721129c010])) (.tip ([0x1736ccd463068ba12a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x1736ccd1c3118b9a2a9c72f1284010])) (.tip ([0x1736ccd1c3084b9a2abc746129c010])))
    (.tip ([0x1736ccd213118ba72abc71c1268010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1736ccd1a3118ba72abc7211270010])) (.tip ([0x1736ccd1c3118baf2a68721129c010]))) (.fork (.tip
    ([0x1736ccd1a3118b9c2abc7271284010])) (.tip ([0x1736ccd463068ba12abc71c129c010])))) (.fork
    (.fork (.tip ([0x1736ccd1c3068ba72abc7461284010])) (.tip ([0x1736ccd1c3118b9a2a8472f129c010])))
    (.tip ([0x1736ccd2130bcb9a2a9c71c1318010])))) (.fork (.fork (.fork (.tip
    ([0x1736ccd463068baf2a707271284010])) (.tip ([0x1736ccd463070baf2a9c7211268010]))) (.fork (.tip
    ([0x1736ccd463068baf2a9c7211270010])) (.tip ([0x1736ccd213068bc62abc71c129c010])))) (.fork
    (.fork (.tip ([0x1736ccd273118b9a2abc7211270010])) (.tip ([0x1736ccd1c3068bc62abc721129c010])))
    (.tip ([0x1736ccd273068bc62abc71c1284010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1736ccd2730bcb9a2b1871c1284010])) (.tip ([0x1736ccd2f3118b9a2a8471c129c010]))) (.fork (.tip
    ([0x1736ccd1c3118b9a2abc7271284010])) (.tip ([0x1736ccd213118b9a2abc71c129c010])))) (.fork
    (.fork (.tip ([0x1736ccd1c3118b9a2a9c72f1284010])) (.tip ([0x1736ccd463070baf2a8471a129c010])))
    (.tip ([0x1736ccd2130bcb9a2b1871c129c010])))) (.fork (.fork (.fork (.tip
    ([0x1736ccd463068baf2a707271284010])) (.tip ([0x1736ccd463068b9c2abc721129c010]))) (.fork (.tip
    ([0x1736ccd463068baf2a9c7211270010])) (.tip ([0x1736ccd2f3118b9a2a8471c129c010])))) (.fork
    (.fork (.tip ([0x1736ccd1c3068bc62a9c72f1284010])) (.tip ([0x1736ccd1c3084b9a2a9c74612bc010])))
    (.tip ([0x1736ccd1a3118ba72abc71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1736ccd2f3118b9a2a9c71c1284010])) (.tip ([0x1736ccd1c3118b9a2abc721129c010]))) (.fork (.tip
    ([0x1736ccd1c3068bc62abc7271284010])) (.tip ([0x1736ccd213118b9a2a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x1736ccd1c3118baf2a9c71a1284010])) (.tip ([0x1736ccd1c3118b9a2a8472f129c010])))
    (.tip ([0x1736ccd2f3118b9a2a9c71c1284010])))) (.fork (.fork (.fork (.tip
    ([0x1736ccd463068baf2a9c71c1284010])) (.tip ([0x1736ccd4630bcb9a2a9c7211270010]))) (.fork (.tip
    ([0x1736ccd1c3118ba72abc7211268010])) (.tip ([0x1736ccd1a3118b9c2a8472f129c010])))) (.fork
    (.fork (.tip ([0x1736ccd273118b9a2abc71c1284010])) (.tip ([0x1736ccd1c3118b9a2abc721129c010])))
    (.tip ([0x1736ccd2f3118b9a2a70721129c010]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x33365cd46309cbaf2a687211270010])) (.tip
    ([0x33365cd463068baf2a70721129c010]))) (.fork (.tip ([0x33365cd463068baf2a9c71c1284010])) (.tip
    ([0x33365cd463070b9a2a9c72112bc010])))) (.fork (.fork (.tip
    ([0x33365cd1c3068baf2a9c7461284010])) (.tip ([0x33365cd1c30bcb9a2a9c7211318010]))) (.tip
    ([0x33365cd463068ba72abc7211270010])))) (.fork (.fork (.fork (.tip
    ([0x33365cd2f3068bc62a9c71c1284010])) (.tip ([0x33365cd4630bcb9a2a70721129c010]))) (.fork (.tip
    ([0x33365cd1a3118b9c2a9c72f1284010])) (.tip ([0x33365cd463068ba12a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x33365cd463068baf2a9c71c1284010])) (.tip ([0x33365cd463070ba12abc71a129c010])))
    (.tip ([0x33365cd463068baf2a9c71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x33365cd463068baf2a9c7211270010])) (.tip ([0x33365cd463068baf2a8471c129c010]))) (.fork (.tip
    ([0x33365cd463068b9c2abc7271284010])) (.tip ([0x33365cd213068bc62abc71c129c010])))) (.fork
    (.fork (.tip ([0x33365cd463070ba72abc71a1284010])) (.tip ([0x33365cd1c3118baf2a8471a129c010])))
    (.tip ([0x33365cd463084baf2a9c71c1268010])))) (.fork (.fork (.fork (.tip
    ([0x33365cd1a3118baf2a707271284010])) (.tip ([0x33365cd1c3068bc62abc721129c010]))) (.fork (.tip
    ([0x33365cd1c3068baf2a9c7211318010])) (.tip ([0x33365cd463084b9a2abc71c129c010])))) (.fork
    (.fork (.tip ([0x33365cd46309cb9a2abc7211270010])) (.tip ([0x33365cd463070b9a2abc721129c010])))
    (.tip ([0x33365cd463068ba72abc71c1284010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x33365cd46309cbaf2a6871c1284010])) (.tip ([0x33365cd463068baf2a8471c129c010]))) (.fork (.tip
    ([0x33365cd2f3118b9a2a9c7211270010])) (.tip ([0x33365cd463068b9c2a9c72112bc010])))) (.fork
    (.fork (.tip ([0x33365cd1c3118b9a2a9c72f1284010])) (.tip ([0x33365cd1c3068bc62a9c72112bc010])))
    (.tip ([0x33365cd463084baf2a6871c129c010])))) (.fork (.fork (.fork (.tip
    ([0x33365cd1c3118baf2a687271284010])) (.tip ([0x33365cd1c3118b9a2abc721129c010]))) (.fork (.tip
    ([0x33365cd1c30bcb9a2b18721129c010])) (.tip ([0x33365cd213118b9a2a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x33365cd4630bcb9a2a9c71c1284010])) (.tip ([0x33365cd463070ba12a9c71a12bc010])))
    (.tip ([0x33365cd213068ba72abc71c1318010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x33365cd463068baf2a9c71c1284010])) (.tip ([0x33365cd463068baf2a70721129c010]))) (.fork (.tip
    ([0x33365cd463070b9a2abc7271284010])) (.tip ([0x33365cd213118b9a2abc71c129c010])))) (.fork
    (.fork (.tip ([0x33365cd46309cb9a2abc71c1284010])) (.tip ([0x33365cd1c30bcb9a2a84746129c010])))
    (.tip ([0x33365cd463068baf2a9c71c1284010])))) (.fork (.fork (.fork (.tip
    ([0x33365cd2f3068bc62a707271284010])) (.tip ([0x33365cd1c3118baf2a9c7211268010]))) (.fork (.tip
    ([0x33365cd1a3118baf2a9c7211270010])) (.tip ([0x33365cd213118b9a2abc71c129c010])))) (.fork
    (.fork (.tip ([0x33365cd46309cb9a2abc71c1284010])) (.tip ([0x33365cd1c3118b9a2abc721129c010])))
    (.tip ([0x33365cd463068baf2a70721129c010]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x33365cd273068baf2b187211270010])) (.tip ([0x33365cd463068baf2a8471c129c010]))) (.fork (.tip
    ([0x33365cd2f3118b9a2a9c71c1284010])) (.tip ([0x33365cd1c3068bc62a9c72112bc010])))) (.fork
    (.fork (.tip ([0x33365cd1c30bcb9a2a9c7461284010])) (.tip ([0x33365cd1c3118b9a2a9c72112bc010])))
    (.tip ([0x33365cd46309cb9a2abc7211270010])))) (.fork (.fork (.fork (.tip
    ([0x33365cd1a3118ba72abc71c1284010])) (.tip ([0x33365cd463068b9c2abc721129c010]))) (.fork (.tip
    ([0x33365cd1c3118baf2a68721129c010])) (.tip ([0x33365cd1a3118ba12a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x33365cd463070b9a2a9c72f1284010])) (.tip ([0x33365cd1c3068ba12abc746129c010])))
    (.tip ([0x33365cd463084ba72abc71c1268010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x33365cd463068ba72abc7211270010])) (.tip ([0x33365cd463070baf2a68721129c010]))) (.fork (.tip
    ([0x33365cd1c3118b9a2abc7271284010])) (.tip ([0x33365cd1a3118ba12abc71c129c010])))) (.fork
    (.fork (.tip ([0x33365cd463068ba72abc71c1284010])) (.tip ([0x33365cd463070b9a2a8472f129c010])))
    (.tip ([0x33365cd213068baf2a9c71c1318010])))) (.fork (.fork (.fork (.tip
    ([0x33365cd2f3118b9a2a707271284010])) (.tip ([0x33365cd1c3118b9a2abc721129c010]))) (.fork (.tip
    ([0x33365cd1c30bcb9a2a9c7211318010])) (.tip ([0x33365cd463068ba12abc71c129c010])))) (.fork
    (.fork (.tip ([0x33365cd273068bc62abc7211270010])) (.tip ([0x33365cd463068b9c2abc721129c010])))
    (.tip ([0x33365cd273118b9a2abc71c1284010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x33365cd273068baf2b1871c1284010])) (.tip ([0x33365cd4630bcb9a2a8471c129c010]))) (.fork (.tip
    ([0x33365cd463070b9a2abc7271284010])) (.tip ([0x33365cd463084b9a2abc71c129c010])))) (.fork
    (.fork (.tip ([0x33365cd1c3068bc62a9c72f1284010])) (.tip ([0x33365cd1c3118b9a2a9c72112bc010])))
    (.tip ([0x33365cd213068baf2b1871c129c010])))) (.fork (.fork (.fork (.tip
    ([0x33365cd1c30bcb9a2b187271284010])) (.tip ([0x33365cd2f3118b9a2a70721129c010]))) (.fork (.tip
    ([0x33365cd1c3118baf2a9c7211268010])) (.tip ([0x33365cd1a3118baf2a8471c129c010])))) (.fork
    (.fork (.tip ([0x33365cd463068b9c2a9c72f1284010])) (.tip ([0x33365cd1c3068ba12a9c74612bc010])))
    (.tip ([0x33365cd463068ba72abc71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x33365cd4630bcb9a2a9c71c1284010])) (.tip ([0x33365cd463070b9a2abc721129c010]))) (.fork (.tip
    ([0x33365cd463068b9c2abc7271284010])) (.tip ([0x33365cd463084b9a2a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x33365cd463070baf2a9c71a1284010])) (.tip ([0x33365cd1c3068bc62a8472f129c010])))
    (.tip ([0x33365cd4630bcb9a2a9c71c1284010])))) (.fork (.fork (.fork (.tip
    ([0x33365cd1c3118baf2a9c71a1284010])) (.tip ([0x33365cd1c3068baf2a9c7211318010]))) (.fork (.tip
    ([0x33365cd463070ba72abc7211268010])) (.tip ([0x33365cd1a3118b9c2abc721129c010])))) (.fork
    (.fork (.tip ([0x33365cd273068bc62abc71c1284010])) (.tip ([0x33365cd463070b9a2abc721129c010])))
    (.tip ([0x33365cd4630bcb9a2a70721129c010])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x33365cd273118baf2a687211270010])) (.tip ([0x33365cd2f3068bc62a70721129c010])))
    (.fork (.tip ([0x33365cd1a3118baf2a9c71c1284010])) (.tip ([0x33365cd1c3118b9a2a9c72112bc010]))))
    (.fork (.fork (.tip ([0x33365cd4630bcb9a2a9c71c1284010])) (.tip
    ([0x33365cd463070b9a2a9c72112bc010]))) (.tip ([0x33365cd1c3068ba72abc7211318010])))) (.fork
    (.fork (.fork (.tip ([0x33365cd463068ba72abc71c1284010])) (.tip
    ([0x33365cd1c30bcb9a2b18721129c010]))) (.fork (.tip ([0x33365cd463070baf2a68721129c010])) (.tip
    ([0x33365cd213068bc62a9c71c12bc010])))) (.fork (.fork (.tip
    ([0x33365cd1c3068baf2a9c7461284010])) (.tip ([0x33365cd1c3118ba12abc71a129c010]))) (.tip
    ([0x33365cd2f3068bc62a9c71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x33365cd1a3118baf2a9c7211270010])) (.tip ([0x33365cd2f3068bc62a8471c129c010]))) (.fork (.tip
    ([0x33365cd1c3068bc62abc7271284010])) (.tip ([0x33365cd463068ba12abc71c129c010])))) (.fork
    (.fork (.tip ([0x33365cd1c3118ba72abc71a1284010])) (.tip ([0x33365cd1c3068baf2a84746129c010])))
    (.tip ([0x33365cd213118baf2a9c71c1268010])))) (.fork (.fork (.fork (.tip
    ([0x33365cd4630bcb9a2a707271284010])) (.tip ([0x33365cd463070b9a2abc721129c010]))) (.fork (.tip
    ([0x33365cd4630bcb9a2a9c7211270010])) (.tip ([0x33365cd213118b9a2abc71c129c010])))) (.fork
    (.fork (.tip ([0x33365cd273118b9a2abc7211270010])) (.tip ([0x33365cd1c3118b9a2abc721129c010])))
    (.tip ([0x33365cd46309cb9a2abc71c1284010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x33365cd273118baf2a6871c1284010])) (.tip ([0x33365cd4630bcb9a2a8471c129c010]))) (.fork (.tip
    ([0x33365cd2f3068bc62a9c7211270010])) (.tip ([0x33365cd1a3118b9c2a9c72112bc010])))) (.fork
    (.fork (.tip ([0x33365cd463068b9c2a9c72f1284010])) (.tip ([0x33365cd463070b9a2a9c72112bc010])))
    (.tip ([0x33365cd213118baf2a6871c129c010])))) (.fork (.fork (.fork (.tip
    ([0x33365cd1c3068baf2b187271284010])) (.tip ([0x33365cd1a3118baf2a70721129c010]))) (.fork (.tip
    ([0x33365cd463070baf2a9c7211268010])) (.tip ([0x33365cd463084b9a2a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x33365cd1c30bcb9a2a9c7461284010])) (.tip ([0x33365cd1c3118ba12a9c71a12bc010])))
    (.tip ([0x33365cd21309cb9a2abc71c1318010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x33365cd1a3118baf2a9c71c1284010])) (.tip ([0x33365cd1c3068baf2b18721129c010]))) (.fork (.tip
    ([0x33365cd1c3118b9a2abc7271284010])) (.tip ([0x33365cd463084b9a2abc71c129c010])))) (.fork
    (.fork (.tip ([0x33365cd1c309cb9a2abc7461284010])) (.tip ([0x33365cd463068b9c2a8472f129c010])))
    (.tip ([0x33365cd1a3118baf2a9c71c1284010])))) (.fork (.fork (.fork (.tip
    ([0x33365cd463070baf2a9c71a1284010])) (.tip ([0x33365cd463068baf2a9c7211270010]))) (.fork (.tip
    ([0x33365cd2f3118b9a2a9c7211270010])) (.tip ([0x33365cd1a3118ba12abc71c129c010])))) (.fork
    (.fork (.tip ([0x33365cd273118b9a2abc71c1284010])) (.tip ([0x33365cd1a3118b9c2abc721129c010])))
    (.tip ([0x33365cd1a3118baf2a70721129c010]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x33365cd2730bcb9a2b187211270010])) (.tip ([0x33365cd1a3118baf2a8471c129c010]))) (.fork (.tip
    ([0x33365cd4630bcb9a2a9c7211270010])) (.tip ([0x33365cd1c3118b9a2a9c72112bc010])))) (.fork
    (.fork (.tip ([0x33365cd463070b9a2a9c72f1284010])) (.tip ([0x33365cd463068b9c2a9c72112bc010])))
    (.tip ([0x33365cd1c309cb9a2abc7211318010])))) (.fork (.fork (.fork (.tip
    ([0x33365cd463070baf2a687271284010])) (.tip ([0x33365cd1c3068bc62abc721129c010]))) (.fork (.tip
    ([0x33365cd1c3068baf2b18721129c010])) (.tip ([0x33365cd463068ba12a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x33365cd1c3118b9a2a9c72f1284010])) (.tip ([0x33365cd1c3084b9a2abc746129c010])))
    (.tip ([0x33365cd213118ba72abc71c1268010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x33365cd1a3118ba72abc7211270010])) (.tip ([0x33365cd1c3118baf2a68721129c010]))) (.fork (.tip
    ([0x33365cd1a3118b9c2abc7271284010])) (.tip ([0x33365cd463068ba12abc71c129c010])))) (.fork
    (.fork (.tip ([0x33365cd1c3068ba72abc7461284010])) (.tip ([0x33365cd1c3118b9a2a8472f129c010])))
    (.tip ([0x33365cd2130bcb9a2a9c71c1318010])))) (.fork (.fork (.fork (.tip
    ([0x33365cd463068baf2a707271284010])) (.tip ([0x33365cd463070baf2a9c7211268010]))) (.fork (.tip
    ([0x33365cd463068baf2a9c7211270010])) (.tip ([0x33365cd213068bc62abc71c129c010])))) (.fork
    (.fork (.tip ([0x33365cd273118b9a2abc7211270010])) (.tip ([0x33365cd1c3068bc62abc721129c010])))
    (.tip ([0x33365cd273068bc62abc71c1284010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x33365cd2730bcb9a2b1871c1284010])) (.tip ([0x33365cd2f3118b9a2a8471c129c010]))) (.fork (.tip
    ([0x33365cd1c3118b9a2abc7271284010])) (.tip ([0x33365cd213118b9a2abc71c129c010])))) (.fork
    (.fork (.tip ([0x33365cd1c3118b9a2a9c72f1284010])) (.tip ([0x33365cd463070baf2a8471a129c010])))
    (.tip ([0x33365cd2130bcb9a2b1871c129c010])))) (.fork (.fork (.fork (.tip
    ([0x33365cd463068baf2a707271284010])) (.tip ([0x33365cd463068b9c2abc721129c010]))) (.fork (.tip
    ([0x33365cd463068baf2a9c7211270010])) (.tip ([0x33365cd2f3118b9a2a8471c129c010])))) (.fork
    (.fork (.tip ([0x33365cd1c3068bc62a9c72f1284010])) (.tip ([0x33365cd1c3084b9a2a9c74612bc010])))
    (.tip ([0x33365cd1a3118ba72abc71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x33365cd2f3118b9a2a9c71c1284010])) (.tip ([0x33365cd1c3118b9a2abc721129c010]))) (.fork (.tip
    ([0x33365cd1c3068bc62abc7271284010])) (.tip ([0x33365cd213118b9a2a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x33365cd1c3118baf2a9c71a1284010])) (.tip ([0x33365cd1c3118b9a2a8472f129c010])))
    (.tip ([0x33365cd2f3118b9a2a9c71c1284010])))) (.fork (.fork (.fork (.tip
    ([0x33365cd463068baf2a9c71c1284010])) (.tip ([0x33365cd4630bcb9a2a9c7211270010]))) (.fork (.tip
    ([0x33365cd1c3118ba72abc7211268010])) (.tip ([0x33365cd1a3118b9c2a8472f129c010])))) (.fork
    (.fork (.tip ([0x33365cd273118b9a2abc71c1284010])) (.tip ([0x33365cd1c3118b9a2abc721129c010])))
    (.tip ([0x33365cd2f3118b9a2a70721129c010])))))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x273718c2f2acc721127000c])) (.tip ([0x333718c272abc71c128400c]))) (.fork (.tip
    ([0x273718c332abc71c128400c])) (.tip ([0x1c3718c332abc721129c00c])))) (.fork (.fork (.tip
    ([0x333718c2f2a9c71c128400c])) (.tip ([0x4636bcc332a70721129c00c]))) (.fork (.tip
    ([0x2f3670c332a9c721131800c])) (.tip ([0x4636ccc2f2a8471c129c00c]))))) (.fork (.fork (.fork
    (.tip ([0x3336bcc462a9c71c128400c])) (.tip ([0x2f3718c332a8471c129c00c]))) (.fork (.tip
    ([0x1c3718c332abc727128400c])) (.tip ([0x213718c332abc71c129c00c])))) (.fork (.fork (.tip
    ([0x1c3718c2f2a9c733128400c])) (.tip ([0x463670c2f2a84733129c00c]))) (.tip
    ([0x333684c2f2a9c71c131800c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x333718c2f2a9c721127000c])) (.tip ([0x2f3718c332a70721129c00c]))) (.fork (.tip
    ([0x4636bcc332a9c721127000c])) (.tip ([0x463670c332abc721129c00c])))) (.fork (.fork (.tip
    ([0x333718c1c2a9c72f128400c])) (.tip ([0x2f3670c332a9c721131800c]))) (.fork (.tip
    ([0x273718c332abc721127000c])) (.tip ([0x4636ccc1c2abc721129c00c]))))) (.fork (.fork (.fork
    (.tip ([0x4636ccc2f2a70727128400c])) (.tip ([0x1c3718c332abc721129c00c]))) (.fork (.tip
    ([0x463670c2f2acc721129c00c])) (.tip ([0x213718c332a9c71c12bc00c])))) (.fork (.fork (.tip
    ([0x2f3718c332a9c71c128400c])) (.tip ([0x1c3718c212abc733129c00c]))) (.tip
    ([0x333718c2f2a9c71c128400c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x273718c2f2acc71c128400c])) (.tip ([0x33369cc462abc71c128400c]))) (.fork (.tip
    ([0x333718c2f2a9c71c128400c])) (.tip ([0x463670c332abc721129c00c])))) (.fork (.fork (.tip
    ([0x2f3670c332a9c746128400c])) (.tip ([0x463670c2f2a9c72112cc00c]))) (.fork (.tip
    ([0x1c3718c272abc72112cc00c])) (.tip ([0x333684c462abc71c129c00c]))))) (.fork (.fork (.fork
    (.tip ([0x463670c2f2acc727128400c])) (.tip ([0x1c3718c2f2acc721129c00c]))) (.fork (.tip
    ([0x333718c1c2abc727128400c])) (.tip ([0x4636ccc212abc71c129c00c])))) (.fork (.fork (.tip
    ([0x1c3718c332a9c72f128400c])) (.tip ([0x463670c332a8472f129c00c]))) (.tip
    ([0x2f3718c332a9c71c128400c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x333718c2f2a9c71c128400c])) (.tip ([0x333718c2f2a8471c129c00c]))) (.fork (.tip
    ([0x333718c1c2abc727128400c])) (.tip ([0x333670c462a9c72112bc00c])))) (.fork (.fork (.tip
    ([0x333718c272abc71c128400c])) (.tip ([0x333670c462a9c72112bc00c]))) (.tip
    ([0x333684c2f2b1871c129c00c])))) (.fork (.fork (.fork (.tip ([0x3336bcc462a70727128400c])) (.tip
    ([0x2f3718c332a70721129c00c]))) (.fork (.tip ([0x333718c2f2a9c721127000c])) (.tip
    ([0x4636ccc212a9c71c12bc00c])))) (.fork (.fork (.tip ([0x273718c332abc721127000c])) (.tip
    ([0x1c3718c212a9c73312bc00c]))) (.tip ([0x333684c272abc71c131800c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x33369cc2f2b18721127000c])) (.tip ([0x273718c332abc71c128400c])))
    (.fork (.tip ([0x33369cc462abc71c128400c])) (.tip ([0x333718c1c2abc721129c00c])))) (.fork (.fork
    (.tip ([0x333670c2f2a9c746128400c])) (.tip ([0x463670c332abc721129c00c]))) (.fork (.tip
    ([0x4636ccc2f2a9c721127000c])) (.tip ([0x213718c332abc71c129c00c]))))) (.fork (.fork (.fork
    (.tip ([0x4636ccc272abc71c128400c])) (.tip ([0x4636bcc332a8471c129c00c]))) (.fork (.tip
    ([0x463670c332abc727128400c])) (.tip ([0x333684c462abc71c129c00c])))) (.fork (.fork (.tip
    ([0x333718c2f2a9c71c128400c])) (.tip ([0x1c3718c332a8472f129c00c]))) (.tip
    ([0x333718c2f2a9c71c128400c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x333718c272abc721127000c])) (.tip ([0x4636bcc332a70721129c00c]))) (.fork (.tip
    ([0x1c3718c332abc727128400c])) (.tip ([0x1c3718c332a9c72112bc00c])))) (.fork (.fork (.tip
    ([0x1c3718c272abc733128400c])) (.tip ([0x463670c332a9c72112bc00c]))) (.tip
    ([0x213718c2f2acc71c129c00c])))) (.fork (.fork (.fork (.tip ([0x333718c2f2a70727128400c])) (.tip
    ([0x463670c332abc721129c00c]))) (.fork (.tip ([0x2f3670c332b18721129c00c])) (.tip
    ([0x333718c212a9c71c12bc00c])))) (.fork (.fork (.tip ([0x333718c1c2a9c72f128400c])) (.tip
    ([0x333670c212abc746129c00c]))) (.tip ([0x213718c272abc71c12cc00c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x33369cc2f2b1871c128400c])) (.tip ([0x333718c2f2a70721129c00c]))) (.fork
    (.tip ([0x4636bcc332a9c71c128400c])) (.tip ([0x1c3718c332abc721129c00c])))) (.fork (.fork (.tip
    ([0x463670c332a9c72f128400c])) (.tip ([0x333670c2f2a9c721131800c]))) (.fork (.tip
    ([0x333718c272abc721127000c])) (.tip ([0x463684c332abc71c129c00c]))))) (.fork (.fork (.fork
    (.tip ([0x2f3670c332b18727128400c])) (.tip ([0x333718c2f2a70721129c00c]))) (.fork (.tip
    ([0x4636ccc1c2a9c72f128400c])) (.tip ([0x463684c332abc71c129c00c])))) (.fork (.fork (.tip
    ([0x463670c332a9c72f128400c])) (.tip ([0x2f3670c332a84746129c00c]))) (.tip
    ([0x4636bcc332a9c71c128400c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2f3718c332a9c71c128400c])) (.tip ([0x333718c2f2a8471c129c00c]))) (.fork (.tip
    ([0x463670c332abc727128400c])) (.tip ([0x333718c1c2a9c72112bc00c])))) (.fork (.fork (.tip
    ([0x273718c332abc71c128400c])) (.tip ([0x463670c332a9c72112bc00c]))) (.tip
    ([0x213718c2f2a9c71c12cc00c])))) (.fork (.fork (.fork (.tip ([0x3336bcc462a70727128400c])) (.tip
    ([0x463670c332abc721129c00c]))) (.fork (.tip ([0x333670c2f2a9c721131800c])) (.tip
    ([0x463684c332a9c71c12bc00c])))) (.fork (.fork (.tip ([0x33369cc462abc721127000c])) (.tip
    ([0x333670c212a9c74612bc00c]))) (.tip ([0x333718c272abc71c128400c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x46369cc2f2acc721127000c])) (.tip
    ([0x333718c272abc71c128400c]))) (.fork (.tip ([0x46369cc332abc71c128400c])) (.tip
    ([0x463670c332abc721129c00c])))) (.fork (.fork (.tip ([0x463670c2f2a9c733128400c])) (.tip
    ([0x1c3718c332abc721129c00c]))) (.fork (.tip ([0x333718c2f2a9c721127000c])) (.tip
    ([0x4636bcc332a8471c129c00c]))))) (.fork (.fork (.fork (.tip ([0x333718c272abc71c128400c]))
    (.tip ([0x333718c2f2a8471c129c00c]))) (.fork (.tip ([0x333718c1c2abc727128400c])) (.tip
    ([0x463684c332abc71c129c00c])))) (.fork (.fork (.tip ([0x463670c2f2a9c733128400c])) (.tip
    ([0x333670c2f2a84746129c00c]))) (.tip ([0x2f3684c332a9c71c131800c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4636ccc2f2a9c721127000c])) (.tip ([0x333718c2f2a70721129c00c]))) (.fork (.tip
    ([0x3336bcc462a9c721127000c])) (.tip ([0x333670c462abc721129c00c])))) (.fork (.fork (.tip
    ([0x463670c332a9c72f128400c])) (.tip ([0x1c3718c332a9c72112bc00c]))) (.fork (.tip
    ([0x273670c332abc721131800c])) (.tip ([0x4636ccc1c2a8472f129c00c]))))) (.fork (.fork (.fork
    (.tip ([0x2f3718c332a70727128400c])) (.tip ([0x333718c1c2abc721129c00c]))) (.fork (.tip
    ([0x333670c2f2b18721129c00c])) (.tip ([0x463684c332a9c71c12bc00c])))) (.fork (.fork (.tip
    ([0x2f3670c332a9c746128400c])) (.tip ([0x463670c212abc733129c00c]))) (.tip
    ([0x3336bcc462a9c71c128400c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x46369cc2f2acc71c128400c])) (.tip ([0x33369cc462abc71c128400c]))) (.fork (.tip
    ([0x4636ccc2f2a9c71c128400c])) (.tip ([0x4636ccc1c2abc721129c00c])))) (.fork (.fork (.tip
    ([0x1c3718c332a9c72f128400c])) (.tip ([0x333718c2f2a9c721127000c]))) (.fork (.tip
    ([0x463670c272abc72112cc00c])) (.tip ([0x333718c212abc71c129c00c]))))) (.fork (.fork (.fork
    (.tip ([0x333670c2f2b18727128400c])) (.tip ([0x463670c2f2acc721129c00c]))) (.fork (.tip
    ([0x333670c462abc727128400c])) (.tip ([0x333718c212abc71c129c00c])))) (.fork (.fork (.tip
    ([0x333718c1c2a9c72f128400c])) (.tip ([0x333670c462a8472f129c00c]))) (.tip
    ([0x333718c2f2a9c71c128400c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4636ccc2f2a9c71c128400c])) (.tip ([0x4636ccc2f2a8471c129c00c]))) (.fork (.tip
    ([0x333670c462abc727128400c])) (.tip ([0x463670c332a9c72112bc00c])))) (.fork (.fork (.tip
    ([0x333670c272abc746128400c])) (.tip ([0x1c3718c332a9c72112bc00c]))) (.tip
    ([0x2f3684c332b1871c129c00c])))) (.fork (.fork (.fork (.tip ([0x333718c2f2a70727128400c])) (.tip
    ([0x2f3670c332b18721129c00c]))) (.fork (.tip ([0x463670c2f2a9c72112cc00c])) (.tip
    ([0x333718c212a9c71c12bc00c])))) (.fork (.fork (.tip ([0x46369cc332abc721127000c])) (.tip
    ([0x463670c212a9c73312bc00c]))) (.tip ([0x273684c332abc71c131800c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x2f369cc332b18721127000c])) (.tip ([0x46369cc332abc71c128400c])))
    (.fork (.tip ([0x46369cc332abc71c128400c])) (.tip ([0x333670c462abc721129c00c])))) (.fork (.fork
    (.tip ([0x2f3718c332a9c71c128400c])) (.tip ([0x1c3718c2f2a9c72112cc00c]))) (.fork (.tip
    ([0x4636bcc332a9c721127000c])) (.tip ([0x463684c332abc71c129c00c]))))) (.fork (.fork (.fork
    (.tip ([0x1c3718c2f2acc727128400c])) (.tip ([0x3336bcc462a8471c129c00c]))) (.fork (.tip
    ([0x333670c462abc727128400c])) (.tip ([0x333718c212abc71c129c00c])))) (.fork (.fork (.tip
    ([0x333670c2f2a9c746128400c])) (.tip ([0x333718c1c2a8472f129c00c]))) (.tip
    ([0x4636ccc2f2a9c71c128400c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4636ccc272abc721127000c])) (.tip ([0x3336bcc462a70721129c00c]))) (.fork (.tip
    ([0x463670c332abc727128400c])) (.tip ([0x463670c332a9c72112bc00c])))) (.fork (.fork (.tip
    ([0x463670c272abc733128400c])) (.tip ([0x333718c1c2a9c72112bc00c]))) (.tip
    ([0x463684c2f2acc71c129c00c])))) (.fork (.fork (.fork (.tip ([0x4636bcc332a70727128400c])) (.tip
    ([0x333670c462abc721129c00c]))) (.fork (.tip ([0x1c3718c2f2a9c72112cc00c])) (.tip
    ([0x333684c462a9c71c12bc00c])))) (.fork (.fork (.tip ([0x333670c462a9c72f128400c])) (.tip
    ([0x213670c332abc746129c00c]))) (.tip ([0x463684c272abc71c12cc00c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x2f369cc332b1871c128400c])) (.tip ([0x4636ccc2f2a70721129c00c]))) (.fork
    (.tip ([0x2f3718c332a9c721127000c])) (.tip ([0x333718c1c2abc721129c00c])))) (.fork (.fork (.tip
    ([0x333670c462a9c72f128400c])) (.tip ([0x2f3718c332a9c721127000c]))) (.fork (.tip
    ([0x333670c272abc721131800c])) (.tip ([0x4636ccc212abc71c129c00c]))))) (.fork (.fork (.fork
    (.tip ([0x333718c2f2a70727128400c])) (.tip ([0x333670c2f2b18721129c00c]))) (.fork (.tip
    ([0x1c3718c2f2acc721129c00c])) (.tip ([0x213718c332abc71c129c00c])))) (.fork (.fork (.tip
    ([0x333670c462a9c72f128400c])) (.tip ([0x463670c332a8472f129c00c]))) (.tip
    ([0x3336bcc462a9c71c128400c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4636bcc332a9c71c128400c])) (.tip ([0x2f3718c332a8471c129c00c]))) (.fork (.tip
    ([0x4636ccc1c2abc727128400c])) (.tip ([0x4636ccc1c2a9c72112bc00c])))) (.fork (.fork (.tip
    ([0x273670c332abc746128400c])) (.tip ([0x1c3718c2f2a84733129c00c]))) (.tip
    ([0x463684c2f2a9c71c12cc00c])))) (.fork (.fork (.fork (.tip ([0x1c3718c2f2a9c733128400c])) (.tip
    ([0x4636ccc2f2a70721129c00c]))) (.fork (.tip ([0x2f3718c332a9c721127000c])) (.tip
    ([0x213718c332a9c71c12bc00c])))) (.fork (.fork (.tip ([0x46369cc332abc721127000c])) (.tip
    ([0x213670c332a9c74612bc00c]))) (.tip ([0x4636ccc272abc71c128400c]))))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x333670c212a9c74612bc00c])) (.tip ([0x333684c462a9c71c12bc00c]))) (.tip
    ([0x333684c2f2b1871c129c00c]))) (.fork (.tip ([0x333670c2f2b18721129c00c])) (.tip
    ([0x333718c2f2a70721129c00c])))) (.fork (.fork (.fork (.tip ([0x3336bcc462a70727128400c])) (.tip
    ([0x333718c212abc71c129c00c]))) (.tip ([0x333670c2f2a9c746128400c]))) (.fork (.tip
    ([0x333718c2f2a9c71c128400c])) (.tip ([0x333718c1c2a9c72112bc00c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x333718c2f2a9c71c128400c])) (.tip ([0x333670c462abc721129c00c]))) (.tip
    ([0x333684c462abc71c129c00c]))) (.fork (.tip ([0x333718c212abc71c129c00c])) (.tip
    ([0x333684c462a9c71c12bc00c])))) (.fork (.fork (.tip ([0x333718c1c2a9c72f128400c])) (.tip
    ([0x333718c272abc71c128400c]))) (.fork (.tip ([0x333670c2f2b18727128400c])) (.tip
    ([0x333718c2f2a9c71c128400c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x333718c212a9c71c12bc00c])) (.tip ([0x333718c2f2a9c71c128400c]))) (.tip
    ([0x333670c462a9c72112bc00c]))) (.fork (.tip ([0x333670c462a9c72112bc00c])) (.tip
    ([0x333718c2f2a9c721127000c])))) (.fork (.fork (.tip ([0x333718c272abc71c128400c])) (.tip
    ([0x333718c1c2abc721129c00c]))) (.fork (.tip ([0x333670c2f2a9c721131800c])) (.tip
    ([0x333684c462abc71c129c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x333718c2f2a70721129c00c])) (.tip ([0x333718c1c2abc727128400c]))) (.tip
    ([0x333718c2f2a9c71c128400c]))) (.fork (.tip ([0x33369cc462abc721127000c])) (.tip
    ([0x333670c462abc727128400c])))) (.fork (.fork (.tip ([0x333718c212abc71c129c00c])) (.tip
    ([0x333718c272abc721127000c]))) (.fork (.tip ([0x333718c2f2a9c721127000c])) (.tip
    ([0x333718c1c2abc721129c00c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x33369cc462abc71c128400c])) (.tip ([0x333718c2f2a9c71c128400c]))) (.tip
    ([0x3336bcc462a8471c129c00c]))) (.fork (.tip ([0x333684c272abc71c131800c])) (.tip
    ([0x333718c1c2a9c72f128400c])))) (.fork (.fork (.tip ([0x333718c2f2a8471c129c00c])) (.tip
    ([0x333718c2f2a8471c129c00c]))) (.fork (.tip ([0x333670c2f2a84746129c00c])) (.tip
    ([0x333670c462a9c72112bc00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x333670c212a9c74612bc00c])) (.tip ([0x333670c462a9c72f128400c]))) (.tip
    ([0x333670c2f2b18721129c00c]))) (.fork (.tip ([0x333718c272abc721127000c])) (.tip
    ([0x3336bcc462a9c71c128400c])))) (.fork (.fork (.tip ([0x333718c272abc71c128400c])) (.tip
    ([0x333670c2f2a9c721131800c]))) (.fork (.tip ([0x33369cc462abc71c128400c])) (.tip
    ([0x333718c2f2a70721129c00c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x333670c462a8472f129c00c])) (.tip ([0x333718c272abc71c128400c]))) (.tip
    ([0x333718c212abc71c129c00c]))) (.fork (.tip ([0x333670c462a8472f129c00c])) (.tip
    ([0x333718c2f2a9c721127000c])))) (.fork (.fork (.tip ([0x33369cc2f2b18721127000c])) (.tip
    ([0x333670c2f2a9c746128400c]))) (.fork (.tip ([0x333718c1c2a9c72112bc00c])) (.tip
    ([0x333718c2f2a9c71c128400c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x33369cc2f2b1871c128400c])) (.tip ([0x333718c1c2abc721129c00c]))) (.tip
    ([0x333718c2f2a9c71c128400c]))) (.fork (.tip ([0x333670c272abc721131800c])) (.tip
    ([0x333718c2f2a8471c129c00c])))) (.fork (.fork (.tip ([0x333670c2f2a9c746128400c])) (.tip
    ([0x333718c2f2a8471c129c00c]))) (.fork (.tip ([0x333718c1c2abc727128400c])) (.tip
    ([0x333670c462abc721129c00c])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x333718c2f2a9c721127000c])) (.tip ([0x3336bcc462a9c71c128400c]))) (.tip
    ([0x333718c2f2a8471c129c00c]))) (.fork (.tip ([0x3336bcc462a9c71c128400c])) (.tip
    ([0x333718c1c2a9c72112bc00c])))) (.fork (.fork (.fork (.tip ([0x333718c272abc71c128400c])) (.tip
    ([0x333718c2f2a70721129c00c]))) (.tip ([0x3336bcc462a9c721127000c]))) (.fork (.tip
    ([0x3336bcc462a70721129c00c])) (.tip ([0x333718c1c2abc721129c00c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x333718c272abc721127000c])) (.tip ([0x333670c462abc721129c00c]))) (.tip
    ([0x333684c2f2a9c71c131800c]))) (.fork (.tip ([0x33369cc2f2b1871c128400c])) (.tip
    ([0x333718c2f2a9c71c128400c])))) (.fork (.fork (.tip ([0x333684c272abc71c131800c])) (.tip
    ([0x333670c2f2b18721129c00c]))) (.fork (.tip ([0x333670c272abc746128400c])) (.tip
    ([0x333718c2f2a9c71c128400c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x333670c462a9c72f128400c])) (.tip ([0x333718c1c2a9c72f128400c]))) (.tip
    ([0x333718c1c2a9c72112bc00c]))) (.fork (.tip ([0x333670c2f2a84746129c00c])) (.tip
    ([0x333718c2f2a70721129c00c])))) (.fork (.fork (.tip ([0x333670c212abc746129c00c])) (.tip
    ([0x333718c272abc71c128400c]))) (.fork (.tip ([0x333670c2f2a9c721131800c])) (.tip
    ([0x333718c212a9c71c12bc00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x333718c1c2a8472f129c00c])) (.tip ([0x333670c462abc727128400c]))) (.tip
    ([0x333670c462abc721129c00c]))) (.fork (.tip ([0x333718c272abc721127000c])) (.tip
    ([0x333684c2f2a9c71c131800c])))) (.fork (.fork (.tip ([0x333718c2f2a9c721127000c])) (.tip
    ([0x3336bcc462a70721129c00c]))) (.fork (.tip ([0x3336bcc462a9c721127000c])) (.tip
    ([0x333718c1c2abc721129c00c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x333670c212abc746129c00c])) (.tip ([0x333718c2f2a70721129c00c]))) (.tip
    ([0x333718c2f2a9c721127000c]))) (.fork (.tip ([0x333670c2f2a9c721131800c])) (.tip
    ([0x333718c1c2abc727128400c])))) (.fork (.fork (.tip ([0x333718c272abc71c128400c])) (.tip
    ([0x333670c2f2b18721129c00c]))) (.fork (.tip ([0x333670c462abc727128400c])) (.tip
    ([0x333670c462a9c72112bc00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x333684c462abc71c129c00c])) (.tip ([0x333670c462a9c72f128400c]))) (.tip
    ([0x333718c212a9c71c12bc00c]))) (.fork (.tip ([0x333670c2f2b18727128400c])) (.tip
    ([0x333718c2f2a70727128400c])))) (.fork (.fork (.tip ([0x333718c1c2a8472f129c00c])) (.tip
    ([0x333718c2f2a9c721127000c]))) (.fork (.tip ([0x33369cc462abc71c128400c])) (.tip
    ([0x333718c2f2a8471c129c00c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x33369cc2f2b18721127000c])) (.tip ([0x333718c2f2a9c71c128400c]))) (.tip
    ([0x333718c212abc71c129c00c]))) (.fork (.tip ([0x333718c212a9c71c12bc00c])) (.tip
    ([0x333670c462abc721129c00c])))) (.fork (.fork (.tip ([0x333670c2f2a9c746128400c])) (.tip
    ([0x333670c272abc746128400c]))) (.fork (.tip ([0x333718c1c2abc721129c00c])) (.tip
    ([0x333718c2f2a9c721127000c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x333718c2f2a70727128400c])) (.tip ([0x333684c462abc71c129c00c]))) (.tip
    ([0x333718c2f2a70727128400c]))) (.fork (.tip ([0x333684c2f2b1871c129c00c])) (.tip
    ([0x333670c462abc721129c00c])))) (.fork (.fork (.tip ([0x33369cc462abc721127000c])) (.tip
    ([0x3336bcc462a8471c129c00c]))) (.fork (.tip ([0x333670c272abc721131800c])) (.tip
    ([0x333718c212abc71c129c00c]))))))))) i)

/-- The stage with 14 crossings scanned. -/
noncomputable def stage14 : Stage :=
  readStage 14 234 1 [23, 26, 17, 25, 20, 22, 19, 3, 18, 5, 16, 12, 15, 10, 13,
  6, 11, 4, 8, 1, 2, 7] [(1, 7), (2, 6), (7, 5), (4, 8), (8, 0), (6, 10), (11, 3), (10, 12), (13,
  5), (12, 14), (15, 3), (5, 17), (16, 14), (3, 19), (18, 14), (19, 21), (20, 22), (22, 14), (17,
  25), (25, 23), (23, 27), (26, 14)] (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [] 0 128
  [0x20813600101015c04102547020201e008204d8e040400801040890008080080208136601010004005])) (.tip
  (readGen [0x6ca951c24006] 7 135 [0x1f8130541010210d8182600bf2a05f8002fc2000204002])))
  (.fork (.tip (readGen [0x151c24004] 2 130
  [0x20813600101034003f026c48202025008204d98040404100fc09b2a080802201f8136381010038005])) (.tip
  (readGen [0x151c6c004] 2 130
  [0x940208136541010308041026cc0202060807e04d8e040408800fc0950008080c801f8112001010128007,
  0x8204d8904040d0010408e0008081])))) (.fork (.fork (.tip (readGen [0x1b1c24004] 4 132
  [0xe001f812a3810100b003f026ca8202011808204c09040402200fc08e12080803401f8130541010040007,
  0x8204700040408e00fc0980008080])) (.tip (readGen [0xe2a54c18366c008] 6 134
  [0x10408e1208081c201f813038101027803f026ca8212001020078003]))) (.fork (.tip (readGen
  [0x54d9b1c60006] 5 133
  [0x9a020813000101029c04102380020204e807e04c090404071010409b1c08080d20208112001010090006,
  0xfc09b0008081])) (.tip (readGen [0x91c38c18366c008] 6 134
  [0x8204a8904040e901040951c08081ce01f813054101038403f026cc021c0010201e0004]))))) (.fork (.fork
  (.fork (.tip (readGen [0x60a9b1c24006] 5 133
  [0x26ca8202023007e04c150404032010409812080804e01f01305410e12081003a01f811c241010070007,
  0x1040980008081b6020811c00101024c03f])) (.tip (readGen [0x91c38a95366c008] 4 132
  [0x64020811c241010270041026cc0202049008204d95040409100fc08e0008080e802081303810101b4007,
  0x8204d8e04040e200fc09b1208081]))) (.fork (.tip (readGen [0x5471b1224006] 5 133
  [0x401f813660101014803f026ca8202028808204d98040404e00fc08e12080806802081362410100b8007,
  0x820448004040a100fc09b1208081])) (.tip (readGen [0x54709366c006] 3 131
  [0xb001f813654101034c03f026cc0202068807e04d890404098010409b1c080812001f812a0010101e8006,
  0xfc08e0008081])))) (.fork (.fork (.tip (readGen [0x6c70e1224006] 5 133
  [0x4102540020205e007e04a89040403400fc09b12080806401f81366010100c4004])) (.tip (readGen
  [0x38498366c006] 5 133
  [0x1f813024101038004102547020205c808204a8904040b4010409b120808162020811c0010100c4005]))) (.tip
  (readGen [0x6c7093060006] 5 133
  [0xb6020813024101029803f02547020203e007e04c00040407500fc09b2a08080e202081300010100c8006,
  0xfc0950008081]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x6c702] 1 129
  [0xb6020813654101011c03f022400202006007e04a8e040400a00fc09b30080801201f8130381010008007,
  0x82047000404086010409b0008080])) (.tip (readGen [0x38a95366c006] 3 131
  [0x2001f813660101022803f026ca8202044808204700040405f01040981c08080b401f8112001010064008,
  0x3f026c70202063007e04d8e0404098010408e1208081]))) (.fork (.tip (readGen [0x54c18366c706] 3
  131 [0x1401f813054101018803f026cc020202f807e04d95040404900fc0981c080807e020811200101003c007,
  0x8204c0004040cb00fc08e0008081])) (.tip (readGen [0x54718366c006] 5 133
  [0x92020812a2410102e403f023800202055008204d9804040a100fc0981c080814001f8112001010148009,
  0x20813024101038c04102604820206b00820470004040cd00fc09b2a08081])))) (.fork (.fork (.tip
  (readGen [0x6c7151224006] 5 133
  [0x10408e1208080a201f81365410100d003f025448202019008204c15040402700fc0951c241810074009,
  0x10408e00080816601f81120010102ac03f02544820203a807e04d980404056])) (.tip (readGen
  [0x54d9b1c60006] 7 135 [0xfc09b00080815c01f81120010100e4002]))) (.fork (.tip (readGen
  [0x54702] 5 133 [0x41026c70202053808204d8004040a100fc0980008080d202081120010100b8004])) (.tip
  (readGen [0x151c38c18366c008] 6 134
  [0x820470904040e901040951208081ce01f813054101027803f026cc0212001020150004]))))) (.fork (.fork
  (.fork (.tip (readGen [0xe3060d9b1224008] 4 132
  [0x3e01f811c2410101cc041025470202027807e04709040404500fc0982a080803601f8136601010068006,
  0xfc0890008081])) (.tip (readGen [0x151c6c004] 4 132
  [0x7001f811c2410102c8041023800202054808204d8e040409c010409b3008081340208136541010264006,
  0xfc0951208081]))) (.fork (.tip (readGen [0x18366c004] 2 130
  [0x8201f813038101021c03f026048202035807e04700040405d00fc09b1c08080b201f8112001010050006,
  0xfc0951c08081])) (.tip (readGen [0x9366c70e2a54008] 4 132
  [0x20811c001010388041026ca820206d008204d9804040d900fc09b12080815201f81360010101d0005])))) (.fork
  (.fork (.tip (readGen [0x54d9b1c24006] 7 135
  [0x3f026c0020206f808204a9b120c0807401f81302410100e4003])) (.tip (readGen [0x5470e126c006] 5
  133 [0x20813624101039403f026c4820206a807e0470004040bc00fc09b300808172020812a241010284005])))
  (.tip (readGen [0x1b1c24004] 7 136
  [0x7e04a8e040408101040982a08080f201f812a2410100e8003])))))) (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [0x24002] 1 129
  [0x2081360010101a8041025470202020008204d890404013010409b1c080801801f8136601010014005])) (.tip
  (readGen [0x1b3060a951c24008] 8 136 [0xd817e600c12a0608003042000214001]))) (.fork (.tip
  (readGen [0x1b1c24004] 4 132
  [0x220208136601010114041026c48202018007e04a890404028010408e1208080340208130541010040007,
  0x8204a8004040da00fc08e0008081])) (.tip (readGen [0x54718366c006] 5 133
  [0xac020811c001010334041026cc0202050807e04c0e04040a000fc09b0008080d201f8112001010138006,
  0x1040981208081])))) (.fork (.fork (.tip (readGen [0x15366c7181224008] 6 134
  [0x2380020205b00820448004040a800fc09b2a08c09040807800fc09b1c080805e01f81362410100a4005, 0x41]))
  (.tip (readGen [0x60d9b1c38006] 5 133
  [0x7e04a8004040aa010409b00080814c01f81120010100c4003]))) (.fork (.tip (readGen
  [0x6ca951c38006] 3 131
  [0x8c020812a38101028c03f026c4820203d007e04d80040406600fc09b3008080ca02081120010100a8006,
  0xfc0950008081])) (.tip (readGen [0x24c182a5470e366c00a] 7 135
  [0x41026ca8202073007e04c00040408400f809530001810204003]))))) (.fork (.fork (.fork (.tip
  (readGen [0x60d9b1224006] 3 131
  [0x1f8112001010254041025470202025807e04709040402101040981c08080300208136381010054005])) (.tip
  (readGen [0x6c002] 3 131
  [0x1f811c2410102bc03f023800202051807e04a8e040409800fc09b1c080812c01f8136601010254005]))) (.fork
  (.tip (readGen [0x151c38d9b1224008] 7 136
  [0x7e04a89040408101040982a08080aa01f811c2410100e8003])) (.tip (readGen
  [0x24a951c38c18366c00a] 5 133
  [0xc001f811c0010103700410260a820206b008204d9804040d5010409812080817201f812a0010101fc008,
  0x3f025448202074008204c1504040e301040951c08081])))) (.fork (.fork (.tip (readGen
  [0x1b1c38a951224008] 6 134
  [0x41022400202056808204d890404038010409b30080806c02081365410100d4004])) (.tip (readGen
  [0xe2a54498366c008] 6 134
  [0xd201f813024101038403f026c4820205b008204d9504040b500fc08e120808144020811c0010100d8006,
  0x1040982a08081]))) (.tip (readGen [0x54d9b1c24006] 5 133
  [0x4e01f813638101020803f026cc020203b007e04d95040407501040980008080e201f81362410100d0006,
  0xfc0890008081]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x1b1c24004] 2 130
  [0x3e01f811c24101005c041025470202008808204d95040400e010409b30080801a01f8130381010018008,
  0x41023800202046007e04d80040406e010409b1208080])) (.tip (readGen [0x2470e366c006] 3 131
  [0x5e01f811c24101025803f026ca8202048007e04d98040408d00fc08e0008080e402081303810101b0007,
  0x8204a8e04040d300fc09b1208081]))) (.fork (.tip (readGen [0x151c38d9b1224008] 4 132
  [0xa0020813660101013c0410260a8202026807e04a89040402c00fc08e120808050020812a381010068008,
  0x3f02240020204c807e04a89040407e010409b2a08080])) (.tip (readGen [0x6c7182a54006] 5 133
  [0x9a01f811c00101032403f0260a8202055807e04a8004040a600fc08e00080813601f811200101009c007,
  0x7e04c0904040db010409b2a08081])))) (.fork (.fork (.tip (readGen [0x6ca951c24006] 5 133
  [0xaa02081300010101f003f025448202028808204a8e0404032010409b2a080805c01f81302410100b4006,
  0x1040950008081])) (.tip (readGen [0x6c7182a54006] 7 135
  [0x7e04a8904040be00fc09b2a080815c01f81120010100dc003]))) (.tip (readGen [0x9306070e366c008]
  4 132 [0x1f812a38101034804102604820204b807e04c0e040408e010408e0008080e002081365410101b4005]))))
  (.fork (.fork (.fork (.tip (readGen [0x182a38d9b1224008] 6 134
  [0xfc08e1208080ee020813038101014cd817e540c11c05f8003042000078003])) (.tip (readGen
  [0x38a95366c006] 5 133
  [0x26c70202050808204d9804040a000fc0981c080813a020811c24101023c03f026ca8212001020074006,
  0x1f811c00101029c03f]))) (.fork (.tip (readGen [0x6c702] 3 131
  [0x12020812a381010198041026ca820202f807e04c00040405e01040982a08080920208112001010080007,
  0x8204700040409600fc08e0008081])) (.tip (readGen [0x18366c7092a54008] 6 134
  [0x23800202073807e04c1504040de00fc09b3008081ba01f81302410102f403f026cc022a0010201e0005, 0x41]))))
  (.fork (.fork (.tip (readGen [0x54702] 1 129
  [0x20813600101030003f026c70202023807e04480040404000fc09b30080807a0208136541010028005])) (.tip
  (readGen [0x1b1c384892a54008] 6 134
  [0x8204d8904040dd010409b30080817a020812a2410102b4003]))) (.tip (readGen [0x1b2a547093060008]
  6 134 [0x8204a8004040e400fc09800080810002081365410101f4003]))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readGen [0x1b3060704] 2 130
  [0x1f813038101017004102600020202c808204a8e040403e010408900080800c020813654101000c005])) (.tip
  (readGen [0x151c24004] 6 134 [0x8204d98040408300fc09b2a080810001f81300010101f4003])))
  (.fork (.tip (readGen [0x1b3060a951c24008] 4 132
  [0x20813000101034803f026048202026808204d95040404301040982a08080580208130381010040005])) (.tip
  (readGen [0x5470e366c006] 3 131
  [0x8c01f813660101031403f0260a8202061807e04a8e040408900fc0950008080cc01f8112001010130008,
  0x4102544820206980820470004040ce00fc09b2a08081])))) (.fork (.fork (.tip (readGen
  [0x6c7181224006] 5 133
  [0xfc0981208080ea01f812a3810100b4041025448202013807e04d95040402400fc0981c241810074007,
  0x4102380020205880820448004040a6])) (.tip (readGen [0x54718366c006] 7 135
  [0x7e04c0904040e600fc09b120808176020811c0010102b8041026ca8212001020154004]))) (.fork (.tip
  (readGen [0x18366c704] 4 132
  [0x9e0208136601010294041026000202052008204700040409f00fc0982a08080c60208112001010114006,
  0xfc0950008081])) (.tip (readGen [0x54709366c006] 5 133
  [0x7e04d9504040e500fc09b3008081c601f8136001010208003]))))) (.fork (.fork (.fork (.tip
  (readGen [0x18366ca951c24008] 4 132
  [0xf6020812a24101013c03f025470202022808204c150404043010409b30080805802081302410100ac007,
  0x7e04a8004040d400fc0980008080])) (.tip (readGen [0x2470e2a54c18366c00a] 5 133
  [0xac01f81302410102d003f023848202050007e04d950404093010409b30080811e01f811c0010101d8008,
  0x41026070202071808204c1504040e001040981c08081]))) (.fork (.tip (readGen
  [0x151c60d9b1224008] 6 134
  [0x1f811200101027803f026048202041808204d95040405300fc08e12080806c01f811c2410100a4005])) (.tip
  (readGen [0x24c182a5470e366c00a] 5 133
  [0xb601f813654101035803f0260a820206a808204c09040409b00fc0981c080812601f812a0010101f0006,
  0xfc08e0008081])))) (.fork (.fork (.tip (readGen [0x1b1c24004] 6 134
  [0x4102540020206e807e04d95040403800fc09512080806a02081302410100cc004])) (.tip (readGen
  [0x38a95126c006] 5 133
  [0x1f81366010102d003f026ca8202059807e0470904040a1010409b12080811e020811c0010100d0005]))) (.tip
  (readGen [0x1b1c24004] 4 132
  [0x4a01f812a3810101f8041026ca820203a008204d98040407301040980008080e001f81362410100c0007,
  0x7e04a8004040da01040890008081]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0x1b2a54704] 2 130
  [0x84020813600101019003f025470202030807e04c15040403e00fc089000808022020813660101002c006,
  0xfc0950008081])) (.tip (readGen [0xe2a54c18366c008] 4 132
  [0x3801f8130381010268041023848202049008204d95040408b00fc08e0008080c601f811200101006c008,
  0x3f026070202064007e04c15040409f00fc09b3008081]))) (.fork (.tip (readGen [0x5471b1224006] 3
  131 [0x3001f813654101013003f026cc0202025807e04a89040402a00fc08e12080804a0208136381010064006,
  0xfc0890008081])) (.tip (readGen [0x6c70e2a54006] 3 131
  [0x9601f811c001010318041025400202051807e047000404098010409b0008080be01f8112001010094008,
  0x41026c4820206c007e04d9504040ce00fc09b3008081])))) (.fork (.fork (.tip (readGen
  [0x1b2a5470e1224008] 4 132
  [0x7002081362410101f803f025448202028008204a8e0404030010409b12080805802081366010100ac006,
  0x1040950008081])) (.tip (readGen [0x18366c70e2a54008] 6 134
  [0x3f02544820205e807e04d9504040ac010409b00080815002081120010100d8004]))) (.tip (readGen
  [0x9366c004] 2 130
  [0x1f812a381010340041026c4820204a007e04d8e040408c010408e0008080dc02081366010101ac005])))) (.fork
  (.fork (.fork (.tip (readGen [0x38d9b1224006] 5 133
  [0x7e04709040407501040951c08080a26c0bf3006095030400182100003a0208130541010070004])) (.tip
  (readGen [0x54718366c006] 5 133
  [0x7201f811c2410102d0041023800202055007e04c0e04040a0010409b1c080813a01f813654101026c007,
  0x8204c1504040e800fc0951208081]))) (.fork (.tip (readGen [0x181c38a95366c008] 4 132
  [0x1f813638101031003f02607020204e007e04c09040406d00fc08e0008080c001f8112001010058005])) (.tip
  (readGen [0x6c7092a54006] 5 133
  [0xca01f813660101037003f0260a820206d807e04d8904040bc00fc09512080815601f812a0010101d4006,
  0x10408e0008081])))) (.fork (.fork (.tip (readGen [0x6c7151224006] 8 137
  [0x1f81305410100ec001])) (.tip (readGen [0x604892a5470e366c00a] 7 135
  [0x4102380020205f008204d9504040bb01040981208a80040808100fc0892a001810154004]))) (.tip
  (readGen [0x9366ca951c38008] 4 132
  [0x7e04a8004040e2010409b0008080fc02081366010101ec003])))))) (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [0x6cc181c24006] 3 131
  [0x2081300010101b0041025470202021008204c0e0404020010409812080802a01f813654101001c005])) (.tip
  (readGen [0xe366c004] 2 130
  [0x10020813660101021c03f023800202030807e04700040405c01040981c08080b201f811200101005c009,
  0x1f812a38101030803f026c7020204a008204709040408c010409b2a08081]))) (.fork (.tip (readGen
  [0x153060d9b1c24008] 6 134
  [0x23800202070808204c0004040de010409b30080807001f81302410100a4041026ca821c241020078005, 0x3f]))
  (.tip (readGen [0x151c6c004] 4 132
  [0x8e01f813660101031004102544820205c007e0470004040a9010409b0008080d001f8112001010140008,
  0x41026c48202071008204d9804040c8010409b2a08081])))) (.fork (.fork (.tip (readGen
  [0x60d9b1c38a95122400a] 5 133
  [0xa401f811c24101013803f026048202023007e04a89040403100fc09b2a080804e020813624101009000a,
  0x10408e00080816801f81120010102a803f02604820203b008204c150404056010408e1208080])) (.tip
  (readGen [0x1b1c60004] 6 134 [0x7e04a8004040ac010409b2a080815001f81120010100cc003])))
  (.fork (.tip (readGen [0x1b2a54704] 4 132
  [0x1f812a00101031c041025470202052807e04d95040406801040980008080ce02081120010100b0005])) (.tip
  (readGen [0x151c24c18366c008] 8 136 [0x3f026ca8230001020214001]))))) (.fork (.fork (.fork
  (.tip (readGen [0x6070e2a54d9b122400a] 5 133
  [0x7e04480040409d010409b1c080809c01f811c241010090041026ca8230381020074004])) (.tip (readGen
  [0xe366c004] 4 132
  [0x3e01f813654101027003f02547020204c808204c0e0404097010408e12080812201f811c241010238007,
  0x7e0470004040a5010409b3008081]))) (.fork (.tip (readGen [0x18366c7151224008] 6 134
  [0x4544820403c008204d9804384820402a007e04c15040403600fc09b30080806a01f81305410100a4006,
  0x3f023800202074807e04d98])) (.tip (readGen [0x151c24c18366c008] 6 134
  [0xc201f811c00101037803f026cc020206b807e04c0904040a200fc09812080813c01f81360010101f4006,
  0x1040981c08081])))) (.fork (.fork (.tip (readGen [0x60d9b1c38a95122400a] 7 135
  [0x820448004040ae010409b12080807201f81365410100dc003])) (.tip (readGen
  [0x604891c38a95366c00a] 7 135 [0x8204d8e04040bb010409b12080816e020811c0010100e4003]))) (.tip
  (readGen [0x153060d9b1c24008] 6 134
  [0x1f813000101037803f026070202041808204d95040407700fc09b30080807001f81302410100d8005]))))) (.fork
  (.fork (.fork (.fork (.tip (readGen [0x54d9b1c24006] 3 131
  [0x200208136541010110041026c48202012807e04709040401900fc09b30080801e01f813038101001c007,
  0x7e04d8004040d8010408e0008081])) (.tip (readGen [0x2470e366c006] 5 133
  [0x1040982a080812601f813654101023c03f02380020203a808204700040403201040891c001810074007,
  0x4102547020206a807e04c0904040b1]))) (.fork (.tip (readGen [0x151c60d9b1224008] 6 134
  [0x1200101027803f026cc15060405400fc09b12080805e01f811c2410100a4041026ca8230381020078006,
  0xfc08900080814401f81])) (.tip (readGen [0x1b1c54004] 4 132
  [0x9801f811c00101031c03f026ca8202054808204a8004040a500fc08e00080813201f81120010100a0008,
  0x4102544820206d008204d9804040cf00fc0982a08081])))) (.fork (.fork (.tip (readGen
  [0x151c24004] 6 134
  [0xfc09b0008081ae01f81300010101f40410254d890604054010409b1c080807002081302410100bc005])) (.tip
  (readGen [0x18366c70e2a54008] 8 136 [0x1f81362410102fc041026ca82120010200ec002]))) (.tip
  (readGen [0x24d9b1c38006] 3 131
  [0x1f812a001010360041026c48202051807e04a8e040407a00fc09b0008080e401f81366010101bc005])))) (.fork
  (.fork (.fork (.tip (readGen [0x182a38d9b1224008] 7 136
  [0xfc08e1208080f20208130381010154002])) (.tip (readGen [0x54718366c006] 7 135
  [0x1040981208081cc01f811c2410102dc03f026ca8212001020154003]))) (.fork (.tip (readGen
  [0x1b1c60004] 4 132
  [0x4a020811c00101025c03f026048202038008204a8e0404067010409b2a08080c00208112001010088007,
  0x8204a8004040cc00fc0980008081])) (.tip (readGen [0x24c18366c70e2a5400a] 7 135
  [0x820470004040e6010409b3008081be01f81302410102b803f026ca82300010201e4004])))) (.fork (.fork (.tip
  (readGen [0x6cc182a54706] 3 131
  [0x20813000101030c0410260a8202033008204c0e040404900fc08900080808401f81365410100fc005])) (.tip
  (readGen [0x1b1c604892a54008] 8 136 [0x8204d9504040bf00fc0892a0018100ec002]))) (.tip
  (readGen [0x6ca951c24006] 5 133
  [0x3f025400202072807e04d95040408200fc09b3008080fe01f81300010101f0004])))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0x6cc02] 1 129
  [0x20813000101016004102547020201e808204c0e0404009010408900080800a0208136381010008005])) (.tip
  (readGen [0x6ca951c24006] 8 137 [0x1f8130541010214001]))) (.fork (.tip (readGen
  [0x6cc151c24006] 3 131
  [0xa201f813024101012c041026ca8202021007e04c15040401200fc0981c080801e01f813638101001c006,
  0x1040980008081])) (.tip (readGen [0x54718366c006] 3 131
  [0x8a020813654101030c03f026070202045007e04a800404065010409b1c08080b401f811200101012c008,
  0x4102604820206880820470004040cb01040982a08081])))) (.fork (.fork (.tip (readGen
  [0x18366c70e1224008] 4 132
  [0x4801f81302410101cc03f026048202022807e04a8e040402b00fc09512080804c01f8136241010088007,
  0x820470004040b001040890008081])) (.tip (readGen [0x151c6c004] 6 134
  [0x8204d8904040d7010408e00080815a020813660101028803f026ca8212001020150004]))) (.fork (.tip
  (readGen [0x6c702] 3 131
  [0x9c020813600101028c041023800202044807e04d98040406200fc0982a08080920208112001010110006,
  0xfc0950008081])) (.tip (readGen [0x2470e2a54c18366c00a] 7 135
  [0x1040981c08081cc01f81302410102dc03f026ca821c0010201e4003]))))) (.fork (.fork (.fork (.tip
  (readGen [0x6ca951c24006] 3 131
  [0xf4020812a24101013003f025470202022008204c150404042010409b12080805401f8136601010048007,
  0x7e04a8004040d300fc09b0008080])) (.tip (readGen [0x2470e366c006] 5 133
  [0xfc09b3008081c001f812a2410102cc0410260a8202049807e04700040407501040891c001810074006,
  0x8204a8e04040e5]))) (.fork (.tip (readGen [0x151c38d9b1224008] 6 134
  [0x200d8182600bf2a05f8002fc200015003f0260a8202029807e04709040403501040982a381810078005,
  0x20812a24101])) (.tip (readGen [0x151c24c18366c008] 4 132
  [0xa801f813654101034803f02604820204d008204c0e040409200fc0950008080f602081363810101b4007,
  0x7e0470004040d900fc0982a08081])))) (.fork (.fork (.tip (readGen [0x18366c70e1224008] 6 134
  [0x8204a8004040bd00fc09512080806c01f81362410100cc003])) (.tip (readGen
  [0x18122470e366c008] 6 134
  [0x2547020205d008204d9504040b600fc09512080816a01f81302410e0008100f0020811c0010100cc005, 0x3f])))
  (.tip (readGen [0x15366c7093060008] 6 134
  [0x26c0020206f008204c0904040a800fc09b1c08080fa01f8136541180008100f001f81300010100e0005, 0x3f])))))
  (.fork (.fork (.fork (.fork (.tip (readGen [0x18366c704] 2 130
  [0xe0208130001010174041026cc020202e008204c15040404800fc08900080801a01f812a38101002c006,
  0x10408e0008081])) (.tip (readGen [0xe366c004] 4 132
  [0x8e020813660101027c03f02547020204c808204709040409100fc0982a080811601f8112001010068006,
  0xfc0951c08081]))) (.fork (.tip (readGen [0x182a6c704] 4 132
  [0x20813000101033003f0260a8202052807e04700040408b010409b2a08080c60208112001010040005])) (.tip
  (readGen [0x182a5470e366c008] 6 134
  [0x4040ac010409b2a080814401f8130541090008100a801f811200101014c041026070212001020078007,
  0x20813024101039004102544820205d008204700])))) (.fork (.fork (.tip (readGen
  [0x60d9b1c38a95122400a] 7 135
  [0x2057007e04d9504604820403c808204d9504384820402a808204d982a0c0807401f81362410100e4006,
  0x20811c0010102dc03f0224002])) (.tip (readGen [0x6c70e2a54006] 5 133
  [0x1f812a2410102f003f026ca8202055807e04d9804040aa010409b00080814e02081120010100d0005]))) (.fork
  (.tip (readGen [0x151c60004] 6 134
  [0x41026c70202054008204d8004040a200fc0981208080fa02081120010100bc004])) (.tip (readGen
  [0x544891c38c18366c00a] 7 135 [0x1f81305410102dc03f026cc021c0010200e8002]))))) (.fork (.fork
  (.fork (.tip (readGen [0xe2a54d9b1224008] 4 132
  [0xe80208136381010140041023848202011808204d98040401b010409b2a080803401f8130381010058007,
  0x8204480040409c00fc08e1208080])) (.tip (readGen [0x5470e366c006] 5 133
  [0x2384820205980820470004040ab010409b2a0808142020813054101026c041025470212001020074008,
  0x7e04d9804040e801040951208081ca01f812a24101035403f]))) (.fork (.tip (readGen
  [0x6070e366c006] 3 131
  [0x2c01f813038101022403f026048202036007e04700040405e00fc09b2a08080b401f8112001010054007,
  0x7e04a8e04040c301040981c08081])) (.tip (readGen [0x24c18366c70e2a5400a] 5 133
  [0xc60208130541010370041026ca820206d807e04c0904040aa00fc0980008080ec02081360010101c4006,
  0x10408e0008081])))) (.fork (.fork (.tip (readGen [0x15366c7181224008] 8 136
  [0x8204d8004040bf00fc095362418100ec002])) (.tip (readGen [0x151c38498366c008] 6 134
  [0x41026048202073807e0470004040bd010409b120808174020812a241010288004]))) (.tip (readGen
  [0x60a9b1c24006] 8 137 [0xfc0981c080810a01f81302410100ec002])))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readGen [0x1b3024004] 2 130
  [0x2081300010101ac041025470202020808204c09040401401040981c080801a01f8136381010018005])) (.tip
  (readGen [0x1b3060a951c24008] 9 138 []))) (.fork (.tip (readGen [0x60d9b1c24006] 5
  133 [0x2544820202b008204c150404046010409b30080806402081302410100c4041026cc021c241020074007,
  0xfc08e0008081c0020812a00101037003f])) (.tip (readGen [0x151c38c18366c008] 4 132
  [0xa8020811c00101033c03f0260a8202064007e04d9804040c700fc0951c080813e01f811200101013c006,
  0x1040951208081])))) (.fork (.fork (.tip (readGen [0x1b1c38a951224008] 4 132
  [0xe8020811c24101014003f025448202018008204d950404028010409b30080804c020813624101008c008,
  0x41023800202059007e0448004040a900fc09b1208080])) (.tip (readGen [0x6c702] 5 133
  [0x3f025400202055808204d9504040a700fc09800080814c01f81120010100c8004]))) (.fork (.tip
  (readGen [0x18366ca951c38008] 4 132
  [0x90020812a001010310041025470202052007e04c09040407b00fc09b0008080ce02081120010100ac006,
  0xfc0950008081])) (.tip (readGen [0x92a5470e366c008] 6 134
  [0x8204d9804040e700fc0982a08081c8020812a001010200003]))))) (.fork (.fork (.fork (.tip
  (readGen [0x181c38d9b1224008] 4 132
  [0x1f811200101025c041025470202026807e04709040402201040981c08080340208136541010058005])) (.tip
  (readGen [0x18366c004] 4 132
  [0x1f811c2410102c003f023800202052007e04c0e040409f00fc0951c080813401f813638101025c005]))) (.fork
  (.tip (readGen [0x60a951c38d9b122400a] 8 137 [0xfc09812080810a01f811c2410100ec002]))
  (.tip (readGen [0x92a5470e366c008] 6 134
  [0xfc08e0008081ba020813654101035c03f02604820205d008204a80040408000fc0892a001810150006,
  0x7e04c1504040e4])))) (.fork (.fork (.tip (readGen [0x6c7151224006] 7 135
  [0x1b02fc00182080007402081305410100dc002])) (.tip (readGen [0x60a95122470e366c00a] 7 135
  [0x205b807e04c0904380020403c80820448e000c080aa02081305410e000810074020811c0010100dc005,
  0x41026ca82]))) (.tip (readGen [0x1b1c24004] 6 134
  [0x8204a8e0404080360609802fca817e000bf080007800fc0982a08080ee01f812a2410100d4004]))))) (.fork
  (.fork (.fork (.fork (.tip (readGen [0x60d9b1c24006] 3 131
  [0xde0208130241010084041026cc0202010007e04709040401801040951c0808024020813054101003c007,
  0x8204700040408d00fc0980008080])) (.tip (readGen [0x91c38c18366c008] 4 132
  [0xa801f81302410102c003f02384820204f807e04c15040409200fc09b30080811c01f811c0010101cc006,
  0x1040951c08081]))) (.fork (.tip (readGen [0x60a951c38d9b122400a] 5 133
  [0xfc09b2a080809c01f812a2410100b4041023848202013807c04a981c0c0803a01f8130381010070007,
  0x4102240020204d807e04c150404051])) (.tip (readGen [0x18366c70e2a54008] 6 134
  [0x20813024101037803f026cc0202056808204d8004040a800fc08e00080813c01f81120010100a4005])))) (.fork
  (.fork (.tip (readGen [0x1b2a547181224008] 6 134
  [0x30544830202a008204a89040405301040951c080806602081365410100bc03f02607022a241020078007,
  0x7e04a8004040ba00fc09812080810002081])) (.tip (readGen [0x6c70e2a54006] 7 135
  [0x10409b1208081be01f81366010102b803f026ca82120010200e8003]))) (.tip (readGen
  [0x24c181c38a95366c00a] 5 133
  [0x3f026c7020206b008204c09040409d00fc0981c080811e020811c0010101c4004])))) (.fork (.fork (.fork
  (.tip (readGen [0x38d9b1224006] 6 135
  [0x7e04709040407801040951c08080a801f8130541010078003])) (.tip (readGen [0x181c38a95366c008]
  6 134 [0x3f02384820205b007e0470004040a800fc09b1c080814401f8136381010278004]))) (.fork (.tip
  (readGen [0x60d9b1c38006] 3 131
  [0x2a01f81302410101bc041025470202032808204c000404062010409b0008080bc0208112001010084007,
  0x7e04a8004040cb010408e0008081])) (.tip (readGen [0x6c7092a54006] 7 135
  [0x3f026ca820206f807e04c0904040be01040892a0018100e8003])))) (.fork (.fork (.tip (readGen
  [0x1b3054704] 2 130
  [0x8201f813038101012003f022400202020807e04d95040403e01040982a080801601f813638101000c006,
  0x1040980008081])) (.tip (readGen [0x60d9b1c384892a5400a] 7 135
  [0x10409b12080817c020812a2410102b8002]))) (.tip (readGen [0x547093060006] 7 135
  [0x1f8136001010398041026ca8230001020204002]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x54d9b3060706] 3 131
  [0x4102607020202f808204c00040405a010409b1c080807e020811200101001c004])) (.tip (readGen
  [0x6cc151c24006] 7 135 [0xfc0980008081cc01f8136541010210002]))) (.fork (.tip (readGen
  [0x6cc151c24006] 5 133 [0x4102600020206b007e04c09040404e01040981c080808c01f81366010100b8004]))
  (.tip (readGen [0x182a5470e366c008] 4 132
  [0x98020813054101031c041026ca8202062008204c0e040408b00fc0950008080ce01f8112001010134007,
  0x8204c0904040d200fc08e0008081])))) (.fork (.fork (.tip (readGen [0x54d9b1c24006] 5 133
  [0x26000202038808204d98040404600fc09b1c080805c01f8130241010090041026ca821c241020074006,
  0x1f811c00101023c041])) (.tip (readGen [0x1b1c38004] 4 132
  [0x3f025400202054808204d8004040a5010409b30080814801f81120010100c0004]))) (.fork (.tip
  (readGen [0x54c18366c706] 5 133
  [0x3f026000202066808204d9804040a7010408e0008081400208112001010118004])) (.tip (readGen
  [0x151c24c18366c008] 6 134
  [0x3f0260a8202073808204d9504040e400fc09800080810602081360010101f4004]))))) (.fork (.fork (.fork
  (.tip (readGen [0x1b1224004] 2 130
  [0x1f8112001010250041025470202025007e04709040401f010409b1c080802e0208136601010050005])) (.tip
  (readGen [0x182a2470e366c008] 6 134
  [0x3654101038403f02604820205a807c04c1504380020403c007e04700040407701040891c001810078006,
  0x1040981c08081c801f81]))) (.fork (.tip (readGen [0x60a951c38d9b122400a] 7 135
  [0x7e04718120c080f26c0c12a05f8e03040017e10000aa02081305410e12081007401f811c2410100dc005,
  0x3f02604820204200])) (.tip (readGen [0x92a5470e366c008] 4 132
  [0xa80208130541010348041026c4820205c007e04a89040409901040951c080812201f812a0010101f8008,
  0x41026ca8202071007e0470004040da010409b3008081])))) (.fork (.fork (.tip (readGen
  [0x6c7181224006] 7 135 [0x8204a8004040be00fc09b2a0808072020812a2410100dc003])) (.tip
  (readGen [0x15122470e366c008] 6 134
  [0x366010103a403f0260a820205a807e04a8904380020403c00820448e000c080a8020811c0010100d4005,
  0x1f81]))) (.tip (readGen [0x60d9b1c24006] 5 133
  [0xb801f812a3810101fc0410260a820203b008204d98040407500fc09b30080806401f81302410100c4006,
  0xfc0950008081]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x60d9b2a54706] 3 131
  [0x8a0208136601010198041026000202032807e04a8e040406200fc0982a080807e01f8112001010048006,
  0xfc0950008081])) (.tip (readGen [0x60a8e366c006] 5 133
  [0x26ca8202050007e04c0e040409b010408e12080812601f01305410900081003a01f8112001010070006,
  0x1f8130381010324041]))) (.fork (.tip (readGen [0x151c60d9b1224008] 4 132
  [0x9e01f813654101013403f025448202015807e04709040402601040981c080803601f8136381010058007,
  0x7e04480040409a00fc0982a08080])) (.tip (readGen [0x18366c70e2a54008] 4 132
  [0x88020812a00101029003f02380020204d007e04c000404063010409b0008080c001f811200101009800a,
  0x1040981208081b201f813054101033c041026ca8202066007e0470004040c8010408e0008081])))) (.fork (.fork
  (.tip (readGen [0x60d9b2a5470e122400a] 5 133
  [0x7202081302410101fc03f025448202029008204a89040404e01040951c080806202081362410100b4006,
  0x1040950008081])) (.tip (readGen [0x1b1c54004] 6 134
  [0x3f02544820206e807e04d9504040ad01040982a080815802081120010100d4004]))) (.tip (readGen
  [0x24c18366c006] 3 131
  [0x1f812a38101034404102604820204a807e04c0e040408d010408e0008080de02081363810101b0005])))) (.fork
  (.fork (.fork (.tip (readGen [0x38a953060d9b122400a] 5 133
  [0x1f811200101028003f02384820203b008204c0e040405200fc08e12080808c01f8136541010070005])) (.tip
  (readGen [0x182a5470e366c008] 6 134
  [0x4040ac00fc09b2a080814401f813654101027803f0260a8212001020150041026070212001020078007,
  0x1f812a2410102e803f02384820205a807e04700]))) (.fork (.tip (readGen [0x1b1c38004] 2 130
  [0xdc020812a381010190041026c00202030808204d98040405d010409b0008080b8020811200101007c008,
  0x3f025400202065008204700040409400fc09b1208080])) (.tip (readGen [0x1b1c24c182a54008] 6 134
  [0x10409b2a08081bc020813054101037403f026048202056008404a98000c080f002081300010101dc006,
  0x7e0470004040e4])))) (.fork (.fork (.tip (readGen [0x1b1c60a951224008] 9 138 [])) (.tip
  (readGen [0x151c60489366c008] 8 136 [0x1f811c0010102fc001]))) (.tip (readGen
  [0x24c18366ca951c3800a] 5 133 [0x7e04a8004040e301040980008080fe02081360010101f0003]))))))
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x15366cc181c24008] 4 132
  [0x41026000202036808204d8e040404300fc0981c08080460208130241010058004])) (.tip (readGen
  [0x38c18366c006] 3 131
  [0x2a020811c2410102340410260a8202045008204d98040408900fc08e0008080c401f8112001010060008,
  0x3f025470202062807e04d98040409600fc0981c08081]))) (.fork (.tip (readGen [0x15366c704] 2 130
  [0x9401f811c00101022003f026ca8202030808204d980404048010408900080801c020813038101000c006,
  0x10409b0008081])) (.tip (readGen [0x5470e366c006] 5 133
  [0x20812a2410103540410260a8202064807e0470004040ab00fc09b2a080814201f8112001010144005])))) (.fork
  (.fork (.tip (readGen [0x1b1c60a951224008] 6 134
  [0x10408e1208080a601f81305410100d4041025448202019807e04d95040402900f80981c24181007800a,
  0x820470004040b5010408900080815801f012a604830203c007e04c09040407701080982a087090408054, 0x0]))
  (.tip (readGen [0x15366c704] 6 134
  [0x7e04d8004040ad010409800080815001f81120010100e0003]))) (.fork (.tip (readGen
  [0x6ca951c60006] 5 133
  [0x20812a001010324041025470202053007e04c09040407c00fc09b2a08080d202081120010100b4005])) (.tip
  (readGen [0x24a951c38c18366c00a] 7 135 [0x20813054101039803f026cc022a001020204002])))))
  (.fork (.fork (.fork (.tip (readGen [0x38d9b1224006] 3 131
  [0x9801f811c24101011003f023848202010007e04d95040401900fc09b30080803001f8130381010054008,
  0x3f02240020204b007e04709040407201040951c08080])) (.tip (readGen [0x6070e366c006] 5 133
  [0x23848202058807e0470004040a600fc09b2a080813a020812a38101026c041026070212001020074005, 0x3f])))
  (.fork (.tip (readGen [0x6c002] 1 129
  [0x8001f813638101021803f026c48202035007e04700040405b00fc09b3008080b001f811200101004c006,
  0xfc0951c08081])) (.tip (readGen [0x54709366c006] 7 135
  [0x20813660101039803f02380020206f808204c0904040bb00fc09536001810204004])))) (.fork (.fork (.tip
  (readGen [0x1b1c60a951224008] 8 136 [0x3605f80030410000ec001])) (.tip (readGen
  [0xe2a54498366c008] 8 136 [0x41026ca821c0010200ec001]))) (.tip (readGen [0x60a9b1c24006]
  7 135 [0x3f0260702020421b0304c017e540bf0005f840003c808204a98120c0807401f81302410100dc004])))))
  (.fork (.fork (.fork (.fork (.tip (readGen [0x153060d9b1c24008] 4 132
  [0x8a01f813038101010c041026048202013008204d98040402300fc08e1208080360208136541010040008,
  0x3f02600020206c808204700040409201040982a08080])) (.tip (readGen [0x91c38a95366c008] 6 134
  [0x26cc0202070808204d8e04040d700fc09812080816c01f81365410e0008100f001f811c0010100e0005,
  0x3f]))) (.fork (.tip (readGen [0x5470e3060d9b122400a] 5 133
  [0x2544820203f807e04709040405601040982a08080a40208136601010144041026cc022a381020074006,
  0x1f81120010103a003f])) (.tip (readGen [0x60d9b1c54006] 5 133
  [0xd0020812a2410103700410260a8202066807e04d9804040ab00fc0982a080815401f8112001010158006,
  0xfc08e0008081])))) (.fork (.fork (.tip (readGen [0x547181224006] 7 135
  [0x41026c0020205d808204d95046048204040807e04a9b120c080aa02081363810100e4004])) (.tip
  (readGen [0xe126c004] 4 132
  [0x70020812a2410102c8041026cc0202058007e04d890404091010409b12080811c020811c0010100c0006,
  0x1040951c08081]))) (.tip (readGen [0x93060d9b1c38008] 4 132
  [0x1f812a001010364041026048202052007e04a8e040407b00fc0980008080e601f81360010101c0005])))) (.fork
  (.fork (.fork (.tip (readGen [0x6c70e1224006] 3 131
  [0xe401f813624101011003f025470202015007e04a89040402500fc09b30080804201f8136241010080008,
  0x4102380020205780820448004040a300fc09b1208080])) (.tip (readGen [0x38c18366c006] 5 133
  [0x7e04a8e04040e8010408e1208081c0020813054101028003f026cc0212001020074004]))) (.fork (.tip
  (readGen [0x15366c704] 4 132
  [0x20811c001010270041026c70202034007e04d98040406301040980008080c0020811200101008c005])) (.tip
  (readGen [0x9366c70e2a54008] 8 136 [0x1f81302410102fc001])))) (.fork (.fork (.tip
  (readGen [0x1b3054704] 4 132
  [0x41026000202062007e04d98040406801040981c08080c601f811200101010c004])) (.tip (readGen
  [0x60489366c70e2a5400a] 9 137 []))) (.tip (readGen [0x18366ca951c24008] 6 134
  [0x7e04a8004040e700fc0982a08081060208136601010200003])))))))))

/-- The kept slots of step 14. -/
noncomputable def step14Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 0 1 [])) (.tip (readKept 518 1 []))) (.tip (readKept 265 1 []))) (.fork (.tip (readKept
  143 1 [])) (.tip (readKept 350 1 [0x20813a38101013c001])))) (.fork (.fork (.tip (readKept 52 1
  [])) (.tip (readKept 301 1 [0xfc0800020001]))) (.fork (.tip (readKept 198 1 [0x1040800008001]))
  (.tip (readKept 481 1 [0xfc09d2a08080d8020813a541010194002]))))) (.fork (.fork (.fork (.tip
  (readKept 24 1 [])) (.tip (readKept 282 1 []))) (.fork (.tip (readKept 166 1 [0xfc0800098001]))
  (.tip (readKept 432 1 [0x20813a6c1010028001])))) (.fork (.fork (.tip (readKept 84 1
  [0x20811c2410101fc03f023800202039008204480040406500fc09b1208080b0020812a2410100b8005])) (.tip
  (readKept 322 1 []))) (.fork (.tip (readKept 246 1 [])) (.tip (readKept 500 1
  [0xfc08001c4001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 13 1
  [0x1f813a2410100f4001])) (.tip (readKept 526 1 [0x3f026ca821200102001c001]))) (.tip (readKept 274
  1 []))) (.fork (.tip (readKept 155 1 [])) (.tip (readKept 382 1 [0x20813a6c1010194001])))) (.fork
  (.fork (.tip (readKept 62 1 [])) (.tip (readKept 310 1 [0x1f813a381010204001]))) (.fork (.tip
  (readKept 226 1 [0x7e04a80040407600fc0800180002])) (.tip (readKept 490 1
  [0x8204a89040407901040800190002]))))) (.fork (.fork (.fork (.tip (readKept 35 1 [])) (.tip
  (readKept 290 1 []))) (.fork (.tip (readKept 183 1 [0x7e04709040408301040800084002])) (.tip
  (readKept 457 1 [0x20811c0010101d80410200056010408000fc003])))) (.fork (.fork (.tip (readKept 114
  1 [0x20813a241010094001])) (.tip (readKept 330 1 [0x20813a6c1010178001]))) (.fork (.tip (readKept
  257 1 [0x1040800184001])) (.tip (readKept 509 1 [0x20813a24101002c001]))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.tip (readKept 7 1 [0x1f813a001010108001])) (.tip (readKept 522 1
  [0x1f8112001010104001]))) (.tip (readKept 269 1
  [0x41026ca8202041808204000b401f811c241010100003]))) (.fork (.tip (readKept 149 1
  [0x20813a2410101a4001])) (.tip (readKept 362 1 [0x20813a6c10101d4001])))) (.fork (.fork (.tip
  (readKept 56 1 [])) (.tip (readKept 305 1 [0x7e04d8e040406600fc080003c002]))) (.fork (.tip
  (readKept 212 1 [0x20813a001010138001])) (.tip (readKept 485 1 []))))) (.fork (.fork (.fork (.tip
  (readKept 29 1 [])) (.tip (readKept 286 1 []))) (.fork (.tip (readKept 179 1
  [0x41023848202040008204480040407900fc080015c003])) (.tip (readKept 447 1 [0x1040800060001]))))
  (.fork (.fork (.tip (readKept 94 1 [0x20813a6c10101bc001])) (.tip (readKept 326 1
  [0x20813a2410101c8001]))) (.fork (.tip (readKept 253 1 [])) (.tip (readKept 504 1
  [0x8204480040408301040800188002])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 19 1
  [0x20813a001010134001])) (.tip (readKept 531 1 [0x1f813a541010120001]))) (.tip (readKept 278 1
  []))) (.fork (.tip (readKept 160 1 [])) (.tip (readKept 397 1 [0x20813a6c1010118001])))) (.fork
  (.fork (.tip (readKept 68 1 [0x20813a2410101a0001])) (.tip (readKept 316 1
  [0x1f813a241010118001]))) (.fork (.tip (readKept 231 1 [0x20813a6c1010174001])) (.tip (readKept
  495 1 [0xfc09d1208080ea01f813a241010120002]))))) (.fork (.fork (.fork (.tip (readKept 39 1
  [0x20813a6c1010080001])) (.tip (readKept 294 1 []))) (.fork (.tip (readKept 191 1
  [0xfc08000a8001])) (.tip (readKept 468 1 [])))) (.fork (.fork (.tip (readKept 134 1
  [0x1f813a541010000001])) (.tip (readKept 341 1 [0x7e04000fa02081365410101e4002]))) (.fork (.tip
  (readKept 261 1 [])) (.tip (readKept 514 1 [])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readKept 3 1 [0x1f813a001010064001])) (.tip (readKept 520 1
  [0x1f8112001010100001]))) (.tip (readKept 267 1 [0x1f812a24101020c001]))) (.fork (.tip (readKept
  146 1 [])) (.tip (readKept 358 1 [])))) (.fork (.fork (.tip (readKept 54 1
  [0x1f813a3810100a4001])) (.tip (readKept 303 1 [0x8204a8e0404066010408000d0002]))) (.fork (.tip
  (readKept 209 1 [0xfc0800030001])) (.tip (readKept 483 1 []))))) (.fork (.fork (.fork (.tip
  (readKept 27 1 [0x1f813a24101019c001])) (.tip (readKept 284 1 []))) (.fork (.tip (readKept 171 1
  [0x10408000c4001])) (.tip (readKept 443 1 [])))) (.fork (.fork (.tip (readKept 88 1
  [0x8204d95040408000fc08001cc002])) (.tip (readKept 324 1 []))) (.fork (.tip (readKept 250 1
  [0x20813a24101017c001])) (.tip (readKept 502 1 [])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 16 1 [])) (.tip (readKept 528 1 []))) (.tip (readKept 276 1 [0x1f813a241010000001])))
  (.fork (.tip (readKept 157 1 [0x1f813a2410100b8001])) (.tip (readKept 392 1
  [0x20813a6c1010074001])))) (.fork (.fork (.tip (readKept 65 1 [0x10408000a0001])) (.tip (readKept
  313 1 []))) (.fork (.tip (readKept 229 1 [0x20813a0010101b0001])) (.tip (readKept 493 1
  [0x1f813a241010150001]))))) (.fork (.fork (.fork (.tip (readKept 37 1 [0x20813a2410101bc001]))
  (.tip (readKept 292 1 []))) (.fork (.tip (readKept 187 1
  [0x7e04709040407e00fc08900080809001f811c2410100bc003])) (.tip (readKept 460 1
  [0x1f813a5410101ec001])))) (.fork (.fork (.tip (readKept 121 1 [0x1f813a541010014001])) (.tip
  (readKept 335 1 [0x20813a38101017c001]))) (.fork (.tip (readKept 259 1 [0xfc0800144001])) (.tip
  (readKept 511 1 [0x20813a241010074001]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 9 1 [])) (.tip (readKept 524 1 []))) (.tip (readKept 272 1 [0x20813a241010014001])))
  (.fork (.tip (readKept 153 1 [0x20813a2410101fc001])) (.tip (readKept 372 1
  [0x20813a0010100e4001])))) (.fork (.fork (.tip (readKept 60 1 [])) (.tip (readKept 307 1
  [0x20812a381010154001]))) (.fork (.tip (readKept 224 1 [])) (.tip (readKept 488 1 []))))) (.fork
  (.fork (.fork (.tip (readKept 33 1 [])) (.tip (readKept 288 1 []))) (.fork (.tip (readKept 181 1
  [0x41020005b0104080015c002])) (.tip (readKept 451 1
  [0x3f02380020203e008204d95040407a00fc0890008080f001f812a001010110004])))) (.fork (.fork (.tip
  (readKept 104 1 [0x20813a2410100b4001])) (.tip (readKept 328 1 [0x1f813a2410101ac001]))) (.fork
  (.tip (readKept 255 1 [0xfc0800180001])) (.tip (readKept 506 1 [0x1040800050001])))))) (.fork
  (.fork (.fork (.fork (.tip (readKept 21 1 [])) (.tip (readKept 280 1 []))) (.fork (.tip (readKept
  163 1 [])) (.tip (readKept 407 1 [0x1f813a5410101ac001])))) (.fork (.fork (.tip (readKept 80 1
  [0xfc08001b8001])) (.tip (readKept 320 1 [0x1f813a241010078001]))) (.fork (.tip (readKept 241 1
  [0x20813a001010088001])) (.tip (readKept 498 1 []))))) (.fork (.fork (.fork (.tip (readKept 50 1
  [0x20813a3810100f4001])) (.tip (readKept 298 1 []))) (.fork (.tip (readKept 195 1
  [0x1f811c241010000001])) (.tip (readKept 478 1
  [0x41026ca820203b0082047000404055010408000cc003])))) (.fork (.fork (.tip (readKept 139 1 []))
  (.tip (readKept 345 1
  [0x208136541010208041023848202039007e04700040406501040951208080a601f813638101013c005]))) (.fork
  (.tip (readKept 263 1 [0xfc0800164001])) (.tip (readKept 516 1 [0xfc0800044001]))))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 1 1 [])) (.tip (readKept 519 1
  []))) (.tip (readKept 266 1 []))) (.fork (.tip (readKept 145 1 [0x20813a0010101e8001])) (.tip
  (readKept 357 1 [0x20812a3810101e4001])))) (.fork (.fork (.tip (readKept 53 1 [0x104080007c001]))
  (.tip (readKept 302 1 [0x20813a381010130001]))) (.fork (.tip (readKept 199 1
  [0x20813a6c1010064001])) (.tip (readKept 482 1 []))))) (.fork (.fork (.fork (.tip (readKept 25 1
  [])) (.tip (readKept 283 1 []))) (.fork (.tip (readKept 167 1 [0x20813a6c10101a4001])) (.tip
  (readKept 442 1 [0xfc0800038001])))) (.fork (.fork (.tip (readKept 87 1
  [0x3f026ca820203f008204700040406b0104089000808074020812a241010094004])) (.tip (readKept 323 1
  []))) (.fork (.tip (readKept 248 1 [0x1f813a241010178001])) (.tip (readKept 501 1
  [0x20813a241010194001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 15 1
  [0x20813a2410100a4001])) (.tip (readKept 527 1 []))) (.tip (readKept 275 1
  [0x7e040001a01f811c24101001c002]))) (.fork (.tip (readKept 156 1
  [0x8204a89040408001040800164002])) (.tip (readKept 387 1 [0x20813a5410100e8001])))) (.fork (.fork
  (.tip (readKept 64 1 [])) (.tip (readKept 312 1 [0x10409d1c0808104020813a3810101ec002]))) (.fork
  (.tip (readKept 227 1 [0x20813a0010100e0001])) (.tip (readKept 491 1 [0x1f813a24101014c001])))))
  (.fork (.fork (.fork (.tip (readKept 36 1 [0xfc0800128001])) (.tip (readKept 291 1
  [0x1f812a24101001c001]))) (.fork (.tip (readKept 184 1 [])) (.tip (readKept 458 1
  [0x10409d36080810201f813a6c10101e8002])))) (.fork (.fork (.tip (readKept 119 1
  [0x20813a6c10100bc001])) (.tip (readKept 334 1 [0xfc08000d4001]))) (.fork (.tip (readKept 258 1
  [0x1f813a2410100e4001])) (.tip (readKept 510 1 [0xfc0800148001]))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readKept 8 1 [])) (.tip (readKept 523 1 []))) (.tip (readKept 270 1
  [0x1f813a2410100bc001]))) (.fork (.tip (readKept 151 1 [0x1f813a2410101e0001])) (.tip (readKept
  367 1 [0x20813a6c10100e0001])))) (.fork (.fork (.tip (readKept 58 1 [])) (.tip (readKept 306 1
  [0x1f813a381010108001]))) (.fork (.tip (readKept 220 1 [0x20813a001010170001])) (.tip (readKept
  487 1 [0x1f813a241010208001]))))) (.fork (.fork (.fork (.tip (readKept 31 1 [])) (.tip (readKept
  287 1 [0x1f812a241010100001]))) (.fork (.tip (readKept 180 1 [])) (.tip (readKept 448 1 []))))
  (.fork (.fork (.tip (readKept 99 1 [0x20813a2410101dc001])) (.tip (readKept 327 1
  [0x7e04700040408300fc080018c002]))) (.fork (.tip (readKept 254 1 [])) (.tip (readKept 505 1
  [0x1f813a2410100e8001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 20 1 [])) (.tip
  (readKept 533 1 [0x20813a541010010001]))) (.tip (readKept 279 1 []))) (.fork (.tip (readKept 161 1
  [])) (.tip (readKept 405 1 [0x20813a6c10101c8001])))) (.fork (.fork (.tip (readKept 76 1
  [0x20813a241010160001])) (.tip (readKept 318 1 [0x20813a24101011c001]))) (.fork (.tip (readKept
  236 1 [0x20813a001010110001])) (.tip (readKept 497 1 [0x1f813a24101000c001]))))) (.fork (.fork
  (.fork (.tip (readKept 49 1 [0x1040800058001])) (.tip (readKept 296 1 []))) (.fork (.tip (readKept
  192 1 [])) (.tip (readKept 471 1
  [0x1f811c001010204041026ca820203e008204700040407a010409b0008080b8020812a0010100e0005])))) (.fork
  (.fork (.tip (readKept 138 1 [])) (.tip (readKept 342 1 [0x1f813a541010208001]))) (.fork (.tip
  (readKept 262 1 [])) (.tip (readKept 515 1 [])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readKept 5 1 [0x20813a001010130001])) (.tip (readKept 521 1 []))) (.tip (readKept
  268 1 []))) (.fork (.tip (readKept 147 1 [])) (.tip (readKept 360 1 [0x1f813a381010120001]))))
  (.fork (.fork (.tip (readKept 55 1 [])) (.tip (readKept 304 1 [0x20813a381010178001]))) (.fork
  (.tip (readKept 210 1 [0x20813a6c1010134001])) (.tip (readKept 484 1 [0x10408001a8001]))))) (.fork
  (.fork (.fork (.tip (readKept 28 1 [])) (.tip (readKept 285 1 []))) (.fork (.tip (readKept 172 1
  [0x20813a5410101e0001])) (.tip (readKept 446 1
  [0x8204480040406901040950008080ba01f8136381010108003])))) (.fork (.fork (.tip (readKept 89 1 []))
  (.tip (readKept 325 1 [0xfc08000ec001]))) (.fork (.tip (readKept 252 1 [0x1f813a24101013c001]))
  (.tip (readKept 503 1 [])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 17 1 [])) (.tip
  (readKept 529 1 []))) (.tip (readKept 277 1 []))) (.fork (.tip (readKept 159 1
  [0x1f813a2410101f8001])) (.tip (readKept 396 1 [0x104080009c001])))) (.fork (.fork (.tip (readKept
  66 1 [0x20813a6c101019c001])) (.tip (readKept 314 1 []))) (.fork (.tip (readKept 230 1
  [0x1040800090001])) (.tip (readKept 494 1 [0x41020007400fc0800140002]))))) (.fork (.fork (.fork
  (.tip (readKept 38 1 [0xfc0800024001])) (.tip (readKept 293 1 [0x208136241010100001]))) (.fork
  (.tip (readKept 190 1 [0x20811c241010014001])) (.tip (readKept 467 1
  [0x7e047000404066010408000c8002])))) (.fork (.fork (.tip (readKept 129 1 [0x20813a241010048001]))
  (.tip (readKept 340 1 []))) (.fork (.tip (readKept 260 1 [0x20813a241010070001])) (.tip (readKept
  513 1 [0x1f813a241010004001]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 11 1
  [0x20813a241010080001])) (.tip (readKept 525 1 []))) (.tip (readKept 273 1 []))) (.fork (.tip
  (readKept 154 1 [])) (.tip (readKept 377 1 [0x20813a001010070001])))) (.fork (.fork (.tip
  (readKept 61 1 [])) (.tip (readKept 308 1 []))) (.fork (.tip (readKept 225 1 [])) (.tip (readKept
  489 1 []))))) (.fork (.fork (.fork (.tip (readKept 34 1 [])) (.tip (readKept 289 1
  [0x1f812a241010104001]))) (.fork (.tip (readKept 182 1 [0x1f813a6c10101fc001])) (.tip (readKept
  456 1 [0x1f813a541010204001])))) (.fork (.fork (.tip (readKept 109 1 [0x20813a6c10100b8001]))
  (.tip (readKept 329 1 [0x10408000d0001]))) (.fork (.tip (readKept 256 1 [0x20813a2410100e0001]))
  (.tip (readKept 507 1 [0x1f813a241010028001])))))) (.fork (.fork (.fork (.fork (.tip (readKept 23
  1 [0x1f813a001010174001])) (.tip (readKept 281 1 []))) (.fork (.tip (readKept 165 1
  [0x20813a0010101f0001])) (.tip (readKept 421 1 [0x20813a6c101014c001])))) (.fork (.fork (.tip
  (readKept 81 1 [])) (.tip (readKept 321 1 []))) (.fork (.tip (readKept 245 1 [])) (.tip (readKept
  499 1 []))))) (.fork (.fork (.fork (.tip (readKept 51 1 [])) (.tip (readKept 300 1 []))) (.fork
  (.tip (readKept 197 1 [0xfc09d2a08080fc01f813a5410100bc002])) (.tip (readKept 479 1
  [0x1f813a5410101f0001])))) (.fork (.fork (.tip (readKept 141 1 [])) (.tip (readKept 349 1
  [0x1040800114001]))) (.fork (.tip (readKept 264 1 [0x20813a2410100b8001])) (.tip (readKept 517 1
  [0x20813a241010010001]))))))))))

/-- The pivots of step 14. -/
noncomputable def step14Pivots : Store Pivot :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 135 137 1 (-1) [] [])) (.tip (readPivot 82 196 1 1 []
  [0xfe020811c2410102e403f023848202058007e04a89040406e00fc09b2a08080aa0208136241010134007,
  0x8204700040419800fc0890008082]))) (.tip (readPivot 185 295 1 (-1) [] [0x2081365410102f0001])))
  (.fork (.tip (readPivot 40 42 1 (-1) [] [0x2081363810100ac001])) (.tip (readPivot 366 369 1 1 []
  [0x1b030408005c0001])))) (.fork (.fork (.tip (readPivot 240 243 1 (-1) [] [0x2fc08003c8001]))
  (.tip (readPivot 359 355 1 (-1) [] [0xe02fc0800588001]))) (.fork (.tip (readPivot 128 131 1 (-1)
  [] [0x902fc0800208001])) (.tip (readPivot 158 91 1 (-1) [] [0x902fc0800168001]))))) (.fork (.fork
  (.fork (.tip (readPivot 4 204 1 1 [] [0x304080032c001])) (.tip (readPivot 354 356 1 (-1) []
  [0x1f811c24101068403f026ca8212001020304002]))) (.fork (.tip (readPivot 26 70 1 1 []
  [0x903040800114001])) (.tip (readPivot 72 74 1 (-1) []
  [0x410238002020c8808204480040417500fc0951c08080c801f8136541010134004])))) (.fork (.fork (.tip
  (readPivot 142 450 1 1 [] [0x3040800704001])) (.tip (readPivot 77 79 1 1 []
  [0x8204700040419e01040890008082f401f81363810101a4003]))) (.fork (.tip (readPivot 368 370 1 (-1) []
  [])) (.tip (readPivot 173 175 1 (-1) []
  [0x7e04d9504040b000fc0951208080c8020811c241010154003])))))) (.fork (.fork (.fork (.fork (.tip
  (readPivot 417 419 1 1 [] [])) (.tip (readPivot 237 239 1 (-1) []
  [0x1040950008083a001f81365410103c8002]))) (.fork (.tip (readPivot 22 233 1 1 []
  [0x30408003a0001])) (.tip (readPivot 420 423 1 (-1) [] [0x1b02fc0800698001])))) (.fork (.fork
  (.tip (readPivot 431 434 1 1 [] [0x1b030408006c4001])) (.tip (readPivot 425 427 1 (-1) []
  [0x410238002020da008204d9504041ac00fc0892a001810304003]))) (.fork (.tip (readPivot 247 332 1 1 []
  [0x90304080052c001])) (.tip (readPivot 361 364 1 1 [] [0x1b030408005ac001]))))) (.fork (.fork
  (.fork (.tip (readPivot 18 214 1 1 [] [0x3040800354001])) (.tip (readPivot 203 205 1 (-1) []
  [0x3f0254702020e0807e0470004040d800fc09b2a080819c01f81120010100ac004]))) (.fork (.tip (readPivot
  103 106 1 1 [] [0x9030408001a4001])) (.tip (readPivot 475 477 1 1 []
  [0x10409b0008082f401f811c001010588002])))) (.fork (.fork (.tip (readPivot 378 380 1 (-1) [] []))
  (.tip (readPivot 221 223 1 (-1) []
  [0x3f026c002020ed808204700040415f010409b1c08081e40208112001010134004]))) (.fork (.tip (readPivot
  459 465 1 1 [] [0x1503040800740001])) (.tip (readPivot 472 474 1 (-1) []
  [0x41026ca82020ed807e0470004041d000fc0950008082ea01f8112001010154004]))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.tip (readPivot 2 201 1 1 [] [0x3040800320001])) (.tip (readPivot 346 348 1
  1 [] [0x1f812a2410106a403f0238482020cd807e04700040418400fc09b2a08082d601f8136541010588005])))
  (.tip (readPivot 206 208 1 1 [] [0x7e04d8e04041c400fc08e0008081ba01f81120010100b8003]))) (.fork
  (.tip (readPivot 242 244 1 1 [] [])) (.tip (readPivot 386 389 1 1 [] [0x1503040800610001]))))
  (.fork (.fork (.tip (readPivot 130 132 1 1 [] [0x8204d8004041b700fc0953624181021c002])) (.tip
  (readPivot 391 394 1 (-1) [] [0x1b02fc0800624001]))) (.fork (.tip (readPivot 162 470 1 1 []
  [0x3040800754001])) (.tip (readPivot 408 410 1 1 []
  [0x7e04d89040419e010409b2a0808336020811c0010101e8003]))))) (.fork (.fork (.fork (.tip (readPivot
  433 435 1 (-1) [] [])) (.tip (readPivot 93 96 1 1 [] [0x1b0304080017c001]))) (.fork (.tip
  (readPivot 63 194 1 1 [] [0xe03040800304001])) (.tip (readPivot 339 344 1 1 []
  [0x1b0304080055c001])))) (.fork (.fork (.tip (readPivot 219 222 1 1 [] [0x3040800374001])) (.tip
  (readPivot 118 123 1 1 [] [0x1b030408001e8001]))) (.fork (.tip (readPivot 388 390 1 (-1) []
  [0xfc09512080836801f81120010101f4002])) (.tip (readPivot 452 454 1 (-1) []
  [0x820470004041db00fc09b0008081e401f81120010102c0003])))))) (.fork (.fork (.fork (.fork (.tip
  (readPivot 512 440 1 (-1) [] [0x902fc08006dc001])) (.tip (readPivot 398 400 1 (-1) []
  [0x1040951208083300208136241010644002]))) (.fork (.tip (readPivot 148 169 1 (-1) []
  [0x902fc08002a0001])) (.tip (readPivot 444 309 1 (-1) []
  [0x20811c001010754041026ca82020e0807e04a8004040e8010409b1c080819c01f81120010102a0005])))) (.fork
  (.fork (.tip (readPivot 12 44 1 1 [] [0x9030408000ac001])) (.tip (readPivot 455 462 1 (-1) []
  [0x1502fc0800734001]))) (.fork (.tip (readPivot 317 402 1 (-1) [] [0x902fc0800644001])) (.tip
  (readPivot 469 480 1 (-1) []
  [0x9a020811c0010107100410254002020b8007e047000404157010409b0008081ba01f8112001010148007,
  0x8204d9504041d800fc08e0008083]))))) (.fork (.fork (.fork (.tip (readPivot 140 445 1 1 []
  [0x30408006f0001])) (.tip (readPivot 216 218 1 1 []
  [0x20812a0010107600410238002020a8008204a8e04040ed010409b2a08081ba0208112001010120005]))) (.fork
  (.tip (readPivot 110 112 1 1 [] [0x20812a0010106c4001])) (.tip (readPivot 30 83 1 1 []
  [0x903040800148001])))) (.fork (.fork (.tip (readPivot 414 416 1 (-1) [] [0x208136241010684001]))
  (.tip (readPivot 331 333 1 1 [] [0xfc08e12080831c01f8136381010540002]))) (.fork (.tip (readPivot
  113 116 1 1 [] [0x9030408001cc001])) (.tip (readPivot 90 92 1 (-1) []
  [0x820470004041a100fc08900080831202081365410e12081018201f8136241010208004])))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 439 441 1 (-1) [] [])) (.tip (readPivot 461
  463 1 (-1) []
  [0x20811c00101076c03f026ca82020e8008204a8904041a600fc08e0008082fe01f81120010102e4005]))) (.tip
  (readPivot 188 297 1 (-1) [] [0x6c0c12a05f8e03040017e100018201f811c2410101f4002]))) (.fork (.tip
  (readPivot 59 189 1 1 [] [0xe030408002f0001])) (.tip (readPivot 371 374 1 (-1) []
  [0x2fc08005d4001])))) (.fork (.fork (.tip (readPivot 532 418 1 (-1) [] [0x1502fc0800684001]))
  (.tip (readPivot 376 379 1 1 [] [0x30408005e8001]))) (.fork (.tip (readPivot 150 174 1 (-1) []
  [0x902fc08002b4001])) (.tip (readPivot 381 384 1 (-1) [] [0x1b02fc08005fc001]))))) (.fork (.fork
  (.fork (.tip (readPivot 10 41 1 1 [] [0x9030408000a0001])) (.tip (readPivot 75 78 1 (-1) []
  [0x902fc0800134001]))) (.fork (.tip (readPivot 46 48 1 (-1) [] [])) (.tip (readPivot 168 170 1 1
  [] [0x7e04d9504040ad00fc0951208080be01f81363810100b8003])))) (.fork (.fork (.tip (readPivot 200
  202 1 1 [] [0x3f0254702020de007e0470004040d500fc09b1c080819601f81120010100a0004])) (.tip
  (readPivot 108 111 1 (-1) [] [0x1b02fc08001b8001]))) (.fork (.tip (readPivot 373 375 1 1 [] []))
  (.tip (readPivot 343 530 1 1 []
  [0x3f0254482020d3007e047090404198010408e0008082fe020813638101057c004])))))) (.fork (.fork (.fork
  (.fork (.tip (readPivot 125 127 1 1 [] [])) (.tip (readPivot 251 352 1 1 [] [0x90304080057c001])))
  (.fork (.tip (readPivot 115 117 1 (-1) [] [0x104095000808368020812a2410101f4002])) (.tip
  (readPivot 383 385 1 1 []
  [0x3f0254482020d8807e04d950404184010409b0008082f402081120010101e8004])))) (.fork (.fork (.tip
  (readPivot 508 437 1 (-1) [] [0x902fc08006d0001])) (.tip (readPivot 449 311 1 1 []
  [0x3f0238002020ec008204d9504041c400fc0950008081da01f81120010102b4004]))) (.fork (.tip (readPivot
  249 337 1 1 [] [0x903040800540001])) (.tip (readPivot 363 365 1 (-1) []
  [0xfc09b120808358020811c001010624041026ca8212001020304003]))))) (.fork (.fork (.fork (.tip
  (readPivot 133 136 1 (-1) [] [0x1502fc080021c001])) (.tip (readPivot 213 215 1 (-1) []
  [0x1f812a0010107540410238002020a5808204a8e04040e8010409b0008081b00208112001010114005]))) (.fork
  (.tip (readPivot 105 107 1 (-1) [] [0x8204d8004041ac00fc09536241810304002])) (.tip (readPivot 492
  426 1 (-1) [] [0x902fc08006a4001])))) (.fork (.fork (.tip (readPivot 393 395 1 1 []
  [0x1f81362410106dc041026ca821200102021c002])) (.tip (readPivot 232 234 1 1 []
  [0x3f0254002020e6808204a8004041c400fc09b0008081da020811200101017c004]))) (.fork (.tip (readPivot
  43 45 1 1 [] [0x3f0224002020a8008204a8e04040ad00fc08e12080809002081365410100b8004])) (.tip
  (readPivot 486 347 1 1 [] [0x903040800568001]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readPivot 428 430 1 1 [] [])) (.tip (readPivot 85 271 1 (-1) []
  [0x20811c00101066c0410224002020c200820470904040bc01040951208080e601f8136541010168005]))) (.tip
  (readPivot 228 476 1 (-1) [] [0x2fc080076c001]))) (.fork (.tip (readPivot 496 429 1 1 []
  [0x9030408006b0001])) (.tip (readPivot 406 412 1 (-1) [] [0x1502fc080066c001])))) (.fork (.fork
  (.tip (readPivot 211 217 1 (-1) [] [0x2fc0800360001])) (.tip (readPivot 422 424 1 1 []
  [0x1f811c0010106c4001]))) (.fork (.tip (readPivot 164 473 1 1 [] [0x3040800760001])) (.tip
  (readPivot 32 86 1 1 [] [0x903040800154001]))))) (.fork (.fork (.fork (.tip (readPivot 436 438 1 1
  [] [0x2081365410106dc001])) (.tip (readPivot 98 101 1 (-1) [] [0x902fc0800190001]))) (.fork (.tip
  (readPivot 67 73 1 1 [] [0x903040800120001])) (.tip (readPivot 411 413 1 (-1) []
  [0x41026ca82020d080820448e000c08182020811c0010101f4003])))) (.fork (.fork (.tip (readPivot 235 238
  1 1 [] [0x30408003b4001])) (.tip (readPivot 152 177 1 (-1) [] [0x902fc08002c0001]))) (.fork (.tip
  (readPivot 404 409 1 (-1) [] [0x1b02fc0800660001])) (.tip (readPivot 464 466 1 1 []
  [0x410254482020d48082047000404184010409b2a08082d601f81120010102f0004])))))) (.fork (.fork (.fork
  (.fork (.tip (readPivot 193 299 1 (-1) [] [])) (.tip (readPivot 401 403 1 1 []
  [0x10409b2a080833c020811c0010101cc002]))) (.fork (.tip (readPivot 315 399 1 (-1) []
  [0x902fc0800638001])) (.tip (readPivot 69 71 1 1 []
  [0x410238002020c7008204480040417000fc0951c08080be01f8136241010120004])))) (.fork (.fork (.tip
  (readPivot 120 126 1 1 [] [0x15030408001f4001])) (.tip (readPivot 57 186 1 1 []
  [0xe030408002e4001]))) (.fork (.tip (readPivot 319 415 1 (-1) [] [0x902fc0800678001])) (.tip
  (readPivot 100 102 1 1 []
  [0x3f0254002020d4808204a8904040bc01040951c08080e602081365410101a4004]))))) (.fork (.fork (.fork
  (.tip (readPivot 6 207 1 1 [] [0x3040800338001])) (.tip (readPivot 351 353 1 1 []
  [0x1f811c241010678001]))) (.fork (.tip (readPivot 122 124 1 (-1) [] [0x1f81365410101f4001])) (.tip
  (readPivot 95 97 1 (-1) []
  [0x20812a00101069803f02544820205c808204a8904040b001040951c08080dc0208136241010190005])))) (.fork
  (.fork (.tip (readPivot 14 47 1 1 [] [0x9030408000b8001])) (.tip (readPivot 336 338 1 (-1) []
  [0xfc08e12080832201f813654101057c002]))) (.fork (.tip (readPivot 144 453 1 1 []
  [0x3040800710001])) (.tip (readPivot 176 178 1 1 []
  [0x3f0224002020b5807e04480040416200fc09b1208080d201f811c241010168004])))))))))

/-- The step that scans crossing 14. -/
noncomputable def step14 : Step where
  points := [24, 28]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x3870c04])) (.tip ([0x93870c04]))) (.fork (.tip ([0x93870c04])) (.tip
    ([0x1b3870c04])))) (.fork (.fork (.tip ([0x93870c04])) (.tip ([0xe3870c04]))) (.fork (.tip
    ([0x1c3870c04])) (.tip ([0x93870c04]))))) (.fork (.fork (.fork (.tip ([0x93870c04])) (.tip
    ([0x93870c04]))) (.fork (.tip ([0x1b3870c04])) (.tip ([0x93870c04])))) (.fork (.fork (.tip
    ([0x1b3870c04])) (.tip ([0x1c3870c04]))) (.tip ([0x93870c04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x3870c04])) (.tip ([0xe3870c04]))) (.fork (.tip ([0x3870c04])) (.tip ([0x1c3870c04]))))
    (.fork (.fork (.tip ([0x153870c04])) (.tip ([0x1c3870c04]))) (.fork (.tip ([0x3870c04])) (.tip
    ([0x153870c04]))))) (.fork (.fork (.fork (.tip ([0xe3870c04])) (.tip ([0x1b3870c04]))) (.fork
    (.tip ([0x1c3870c04])) (.tip ([0x93870c04])))) (.fork (.fork (.tip ([0x93870c04])) (.tip
    ([0x1b3870c04]))) (.tip ([0x93870c04])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x93870c04])) (.tip ([0x93870c04]))) (.fork (.tip ([0x93870c04])) (.tip ([0x1c3870c04]))))
    (.fork (.fork (.tip ([0x1c3870c04])) (.tip ([0x1c3870c04]))) (.fork (.tip ([0x1b3870c04])) (.tip
    ([0x93870c04]))))) (.fork (.fork (.fork (.tip ([0x1c3870c04])) (.tip ([0x1b3870c04]))) (.fork
    (.tip ([0x153870c04])) (.tip ([0x93870c04])))) (.fork (.fork (.tip ([0x1b3870c04])) (.tip
    ([0x1c3870c04]))) (.tip ([0x93870c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x93870c04]))
    (.tip ([0x93870c04]))) (.fork (.tip ([0x153870c04])) (.tip ([0x1c3870c04])))) (.fork (.fork
    (.tip ([0x93870c04])) (.tip ([0x1c3870c04]))) (.tip ([0x93870c04])))) (.fork (.fork (.fork (.tip
    ([0xe3870c04])) (.tip ([0xe3870c04]))) (.fork (.tip ([0x3870c04])) (.tip ([0x93870c04]))))
    (.fork (.fork (.tip ([0x3870c04])) (.tip ([0x1b3870c04]))) (.tip ([0x93870c04]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x3870c04])) (.tip ([0x93870c04]))) (.fork (.tip
    ([0x93870c04])) (.tip ([0x153870c04])))) (.fork (.fork (.tip ([0x1c3870c04])) (.tip
    ([0x1c3870c04]))) (.fork (.tip ([0x3870c04])) (.tip ([0x93870c04]))))) (.fork (.fork (.fork
    (.tip ([0x93870c04])) (.tip ([0x93870c04]))) (.fork (.tip ([0x1c3870c04])) (.tip
    ([0x93870c04])))) (.fork (.fork (.tip ([0x93870c04])) (.tip ([0x1b3870c04]))) (.tip
    ([0x93870c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x3870c04])) (.tip ([0xe3870c04])))
    (.fork (.tip ([0x1b3870c04])) (.tip ([0x1b3870c04])))) (.fork (.fork (.tip ([0x1b3870c04]))
    (.tip ([0x1c3870c04]))) (.tip ([0x93870c04])))) (.fork (.fork (.fork (.tip ([0xe3870c04])) (.tip
    ([0x1c3870c04]))) (.fork (.tip ([0x1c3870c04])) (.tip ([0x93870c04])))) (.fork (.fork (.tip
    ([0x153870c04])) (.tip ([0x1c3870c04]))) (.tip ([0x93870c04])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x93870c04])) (.tip ([0xe3870c04]))) (.fork (.tip ([0x93870c04])) (.tip
    ([0x1b3870c04])))) (.fork (.fork (.tip ([0x1c3870c04])) (.tip ([0x1c3870c04]))) (.fork (.tip
    ([0x3870c04])) (.tip ([0x93870c04]))))) (.fork (.fork (.fork (.tip ([0x1c3870c04])) (.tip
    ([0xe3870c04]))) (.fork (.tip ([0x153870c04])) (.tip ([0x93870c04])))) (.fork (.fork (.tip
    ([0x1c3870c04])) (.tip ([0x1c3870c04]))) (.tip ([0x93870c04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x93870c04])) (.tip ([0x93870c04]))) (.fork (.tip ([0x1c3870c04])) (.tip
    ([0x153870c04])))) (.fork (.fork (.tip ([0x93870c04])) (.tip ([0x1c3870c04]))) (.tip
    ([0x93870c04])))) (.fork (.fork (.fork (.tip ([0xe3870c04])) (.tip ([0x1c3870c04]))) (.fork
    (.tip ([0x1c3870c04])) (.tip ([0x93870c04])))) (.fork (.fork (.tip ([0x3870c04])) (.tip
    ([0x1c3870c04]))) (.tip ([0x93870c04])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x3870c04])) (.tip ([0x93870c04]))) (.fork (.tip ([0x93870c04])) (.tip
    ([0x1c3870c04])))) (.fork (.fork (.tip ([0x1c3870c04])) (.tip ([0x1b3870c04]))) (.fork (.tip
    ([0x3870c04])) (.tip ([0x93870c04]))))) (.fork (.fork (.fork (.tip ([0x93870c04])) (.tip
    ([0x93870c04]))) (.fork (.tip ([0x153870c04])) (.tip ([0x93870c04])))) (.fork (.fork (.tip
    ([0x1c3870c04])) (.tip ([0x1c3870c04]))) (.tip ([0x93870c04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x3870c04])) (.tip ([0xe3870c04]))) (.fork (.tip ([0x3870c04])) (.tip ([0x1c3870c04]))))
    (.fork (.fork (.tip ([0x1c3870c04])) (.tip ([0x1b3870c04]))) (.fork (.tip ([0x1c3870c04])) (.tip
    ([0x153870c04]))))) (.fork (.fork (.fork (.tip ([0xe3870c04])) (.tip ([0x153870c04]))) (.fork
    (.tip ([0x1c3870c04])) (.tip ([0x93870c04])))) (.fork (.fork (.tip ([0x1c3870c04])) (.tip
    ([0x1c3870c04]))) (.tip ([0x93870c04])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x93870c04])) (.tip ([0x93870c04]))) (.fork (.tip ([0x93870c04])) (.tip ([0x153870c04]))))
    (.fork (.fork (.tip ([0x1b3870c04])) (.tip ([0x3870c04]))) (.fork (.tip ([0x1c3870c04])) (.tip
    ([0x93870c04]))))) (.fork (.fork (.fork (.tip ([0x1c3870c04])) (.tip ([0x1c3870c04]))) (.fork
    (.tip ([0x1c3870c04])) (.tip ([0x93870c04])))) (.fork (.fork (.tip ([0x153870c04])) (.tip
    ([0x1c3870c04]))) (.tip ([0x93870c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x93870c04]))
    (.tip ([0x93870c04]))) (.fork (.tip ([0x1c3870c04])) (.tip ([0x1c3870c04])))) (.fork (.fork
    (.tip ([0x1c3870c04])) (.tip ([0x1b3870c04]))) (.tip ([0x93870c04])))) (.fork (.fork (.fork
    (.tip ([0xe3870c04])) (.tip ([0x1c3870c04]))) (.fork (.tip ([0x1c3870c04])) (.tip
    ([0x93870c04])))) (.fork (.fork (.tip ([0x3870c04])) (.tip ([0x1c3870c04]))) (.tip
    ([0x93870c04]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3870c04])) (.tip
    ([0x93870c04]))) (.fork (.tip ([0x93870c04])) (.tip ([0x1c3870c04])))) (.fork (.fork (.tip
    ([0x93870c04])) (.tip ([0x1b3870c04]))) (.fork (.tip ([0x3870c04])) (.tip ([0x93870c04])))))
    (.fork (.fork (.fork (.tip ([0x1b3870c04])) (.tip ([0x93870c04]))) (.fork (.tip ([0x1c3870c04]))
    (.tip ([0x93870c04])))) (.fork (.fork (.tip ([0x1c3870c04])) (.tip ([0x153870c04]))) (.tip
    ([0x93870c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x3870c04])) (.tip ([0xe3870c04])))
    (.fork (.tip ([0x1c3870c04])) (.tip ([0x1c3870c04])))) (.fork (.fork (.tip ([0x1c3870c04]))
    (.tip ([0x153870c04]))) (.tip ([0x93870c04])))) (.fork (.fork (.fork (.tip ([0xe3870c04])) (.tip
    ([0x1c3870c04]))) (.fork (.tip ([0x1b3870c04])) (.tip ([0x93870c04])))) (.fork (.fork (.tip
    ([0x1c3870c04])) (.tip ([0x1c3870c04]))) (.tip ([0x93870c04])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x93870c04])) (.tip ([0xe3870c04]))) (.fork (.tip ([0x3870c04])) (.tip
    ([0x153870c04])))) (.fork (.fork (.tip ([0x1c3870c04])) (.tip ([0x3870c04]))) (.fork (.tip
    ([0x1c3870c04])) (.tip ([0x93870c04]))))) (.fork (.fork (.fork (.tip ([0xe3870c04])) (.tip
    ([0x1c3870c04]))) (.fork (.tip ([0x1b3870c04])) (.tip ([0x93870c04])))) (.fork (.fork (.tip
    ([0x1c3870c04])) (.tip ([0x1c3870c04]))) (.tip ([0x93870c04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x93870c04])) (.tip ([0x93870c04]))) (.fork (.tip ([0x153870c04])) (.tip
    ([0x153870c04])))) (.fork (.fork (.tip ([0x1c3870c04])) (.tip ([0x1b3870c04]))) (.tip
    ([0x93870c04])))) (.fork (.fork (.fork (.tip ([0x1b3870c04])) (.tip ([0xe3870c04]))) (.fork
    (.tip ([0x3870c04])) (.tip ([0x93870c04])))) (.fork (.fork (.tip ([0x3870c04])) (.tip
    ([0x1c3870c04]))) (.tip ([0x93870c04]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3874c04])) (.tip ([0x93874c04]))) (.fork (.tip ([0x93874c04])) (.tip
    ([0x1b3874c04])))) (.fork (.fork (.tip ([0x93874c04])) (.tip ([0xe3874c04]))) (.fork (.tip
    ([0x1d3874c04])) (.tip ([0x93874c04]))))) (.fork (.fork (.fork (.tip ([0x93874c04])) (.tip
    ([0x93874c04]))) (.fork (.tip ([0x1b3874c04])) (.tip ([0x93874c04])))) (.fork (.fork (.tip
    ([0x1b3874c04])) (.tip ([0x1d3874c04]))) (.tip ([0x93874c04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x3874c04])) (.tip ([0xe3874c04]))) (.fork (.tip ([0x3874c04])) (.tip ([0x1d3874c04]))))
    (.fork (.fork (.tip ([0x153874c04])) (.tip ([0x1d3874c04]))) (.fork (.tip ([0x3874c04])) (.tip
    ([0x153874c04]))))) (.fork (.fork (.fork (.tip ([0xe3874c04])) (.tip ([0x1b3874c04]))) (.fork
    (.tip ([0x1d3874c04])) (.tip ([0x93874c04])))) (.fork (.fork (.tip ([0x93874c04])) (.tip
    ([0x1b3874c04]))) (.tip ([0x93874c04])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x93874c04])) (.tip ([0x93874c04]))) (.fork (.tip ([0x93874c04])) (.tip ([0x1d3874c04]))))
    (.fork (.fork (.tip ([0x1d3874c04])) (.tip ([0x1d3874c04]))) (.fork (.tip ([0x1b3874c04])) (.tip
    ([0x93874c04]))))) (.fork (.fork (.fork (.tip ([0x1d3874c04])) (.tip ([0x1b3874c04]))) (.fork
    (.tip ([0x153874c04])) (.tip ([0x93874c04])))) (.fork (.fork (.tip ([0x1b3874c04])) (.tip
    ([0x1d3874c04]))) (.tip ([0x93874c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x93874c04]))
    (.tip ([0x93874c04]))) (.fork (.tip ([0x153874c04])) (.tip ([0x1d3874c04])))) (.fork (.fork
    (.tip ([0x93874c04])) (.tip ([0x1d3874c04]))) (.tip ([0x93874c04])))) (.fork (.fork (.fork (.tip
    ([0xe3874c04])) (.tip ([0xe3874c04]))) (.fork (.tip ([0x3874c04])) (.tip ([0x93874c04]))))
    (.fork (.fork (.tip ([0x3874c04])) (.tip ([0x1b3874c04]))) (.tip ([0x93874c04]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x3874c04])) (.tip ([0x93874c04]))) (.fork (.tip
    ([0x93874c04])) (.tip ([0x153874c04])))) (.fork (.fork (.tip ([0x1d3874c04])) (.tip
    ([0x1d3874c04]))) (.fork (.tip ([0x3874c04])) (.tip ([0x93874c04]))))) (.fork (.fork (.fork
    (.tip ([0x93874c04])) (.tip ([0x93874c04]))) (.fork (.tip ([0x1d3874c04])) (.tip
    ([0x93874c04])))) (.fork (.fork (.tip ([0x93874c04])) (.tip ([0x1b3874c04]))) (.tip
    ([0x93874c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x3874c04])) (.tip ([0xe3874c04])))
    (.fork (.tip ([0x1b3874c04])) (.tip ([0x1b3874c04])))) (.fork (.fork (.tip ([0x1b3874c04]))
    (.tip ([0x1d3874c04]))) (.tip ([0x93874c04])))) (.fork (.fork (.fork (.tip ([0xe3874c04])) (.tip
    ([0x1d3874c04]))) (.fork (.tip ([0x1d3874c04])) (.tip ([0x93874c04])))) (.fork (.fork (.tip
    ([0x153874c04])) (.tip ([0x1d3874c04]))) (.tip ([0x93874c04])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x93874c04])) (.tip ([0xe3874c04]))) (.fork (.tip ([0x93874c04])) (.tip
    ([0x1b3874c04])))) (.fork (.fork (.tip ([0x1d3874c04])) (.tip ([0x1d3874c04]))) (.fork (.tip
    ([0x3874c04])) (.tip ([0x93874c04]))))) (.fork (.fork (.fork (.tip ([0x1d3874c04])) (.tip
    ([0xe3874c04]))) (.fork (.tip ([0x153874c04])) (.tip ([0x93874c04])))) (.fork (.fork (.tip
    ([0x1d3874c04])) (.tip ([0x1d3874c04]))) (.tip ([0x93874c04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x93874c04])) (.tip ([0x93874c04]))) (.fork (.tip ([0x1d3874c04])) (.tip
    ([0x153874c04])))) (.fork (.fork (.tip ([0x93874c04])) (.tip ([0x1d3874c04]))) (.tip
    ([0x93874c04])))) (.fork (.fork (.fork (.tip ([0xe3874c04])) (.tip ([0x1d3874c04]))) (.fork
    (.tip ([0x1d3874c04])) (.tip ([0x93874c04])))) (.fork (.fork (.tip ([0x3874c04])) (.tip
    ([0x1d3874c04]))) (.tip ([0x93874c04])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x3874c04])) (.tip ([0x93874c04]))) (.fork (.tip ([0x93874c04])) (.tip
    ([0x1d3874c04])))) (.fork (.fork (.tip ([0x1d3874c04])) (.tip ([0x1b3874c04]))) (.fork (.tip
    ([0x3874c04])) (.tip ([0x93874c04]))))) (.fork (.fork (.fork (.tip ([0x93874c04])) (.tip
    ([0x93874c04]))) (.fork (.tip ([0x153874c04])) (.tip ([0x93874c04])))) (.fork (.fork (.tip
    ([0x1d3874c04])) (.tip ([0x1d3874c04]))) (.tip ([0x93874c04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x3874c04])) (.tip ([0xe3874c04]))) (.fork (.tip ([0x3874c04])) (.tip ([0x1d3874c04]))))
    (.fork (.fork (.tip ([0x1d3874c04])) (.tip ([0x1b3874c04]))) (.fork (.tip ([0x1d3874c04])) (.tip
    ([0x153874c04]))))) (.fork (.fork (.fork (.tip ([0xe3874c04])) (.tip ([0x153874c04]))) (.fork
    (.tip ([0x1d3874c04])) (.tip ([0x93874c04])))) (.fork (.fork (.tip ([0x1d3874c04])) (.tip
    ([0x1d3874c04]))) (.tip ([0x93874c04])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x93874c04])) (.tip ([0x93874c04]))) (.fork (.tip ([0x93874c04])) (.tip ([0x153874c04]))))
    (.fork (.fork (.tip ([0x1b3874c04])) (.tip ([0x3874c04]))) (.fork (.tip ([0x1d3874c04])) (.tip
    ([0x93874c04]))))) (.fork (.fork (.fork (.tip ([0x1d3874c04])) (.tip ([0x1d3874c04]))) (.fork
    (.tip ([0x1d3874c04])) (.tip ([0x93874c04])))) (.fork (.fork (.tip ([0x153874c04])) (.tip
    ([0x1d3874c04]))) (.tip ([0x93874c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x93874c04]))
    (.tip ([0x93874c04]))) (.fork (.tip ([0x1d3874c04])) (.tip ([0x1d3874c04])))) (.fork (.fork
    (.tip ([0x1d3874c04])) (.tip ([0x1b3874c04]))) (.tip ([0x93874c04])))) (.fork (.fork (.fork
    (.tip ([0xe3874c04])) (.tip ([0x1d3874c04]))) (.fork (.tip ([0x1d3874c04])) (.tip
    ([0x93874c04])))) (.fork (.fork (.tip ([0x3874c04])) (.tip ([0x1d3874c04]))) (.tip
    ([0x93874c04]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3874c04])) (.tip
    ([0x93874c04]))) (.fork (.tip ([0x93874c04])) (.tip ([0x1d3874c04])))) (.fork (.fork (.tip
    ([0x93874c04])) (.tip ([0x1b3874c04]))) (.fork (.tip ([0x3874c04])) (.tip ([0x93874c04])))))
    (.fork (.fork (.fork (.tip ([0x1b3874c04])) (.tip ([0x93874c04]))) (.fork (.tip ([0x1d3874c04]))
    (.tip ([0x93874c04])))) (.fork (.fork (.tip ([0x1d3874c04])) (.tip ([0x153874c04]))) (.tip
    ([0x93874c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x3874c04])) (.tip ([0xe3874c04])))
    (.fork (.tip ([0x1d3874c04])) (.tip ([0x1d3874c04])))) (.fork (.fork (.tip ([0x1d3874c04]))
    (.tip ([0x153874c04]))) (.tip ([0x93874c04])))) (.fork (.fork (.fork (.tip ([0xe3874c04])) (.tip
    ([0x1d3874c04]))) (.fork (.tip ([0x1b3874c04])) (.tip ([0x93874c04])))) (.fork (.fork (.tip
    ([0x1d3874c04])) (.tip ([0x1d3874c04]))) (.tip ([0x93874c04])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x93874c04])) (.tip ([0xe3874c04]))) (.fork (.tip ([0x3874c04])) (.tip
    ([0x153874c04])))) (.fork (.fork (.tip ([0x1d3874c04])) (.tip ([0x3874c04]))) (.fork (.tip
    ([0x1d3874c04])) (.tip ([0x93874c04]))))) (.fork (.fork (.fork (.tip ([0xe3874c04])) (.tip
    ([0x1d3874c04]))) (.fork (.tip ([0x1b3874c04])) (.tip ([0x93874c04])))) (.fork (.fork (.tip
    ([0x1d3874c04])) (.tip ([0x1d3874c04]))) (.tip ([0x93874c04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x93874c04])) (.tip ([0x93874c04]))) (.fork (.tip ([0x153874c04])) (.tip
    ([0x153874c04])))) (.fork (.fork (.tip ([0x1d3874c04])) (.tip ([0x1b3874c04]))) (.tip
    ([0x93874c04])))) (.fork (.fork (.fork (.tip ([0x1b3874c04])) (.tip ([0xe3874c04]))) (.fork
    (.tip ([0x3874c04])) (.tip ([0x93874c04])))) (.fork (.fork (.tip ([0x3874c04])) (.tip
    ([0x1d3874c04]))) (.tip ([0x93874c04])))))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip
    289)) (.fork (.tip 146) (.tip 442))) (.fork (.fork (.tip 67) (.tip 359)) (.fork (.tip 221) (.tip
    514)))) (.fork (.fork (.fork (.tip 32) (.tip 321)) (.fork (.tip 181) (.tip 482))) (.fork (.fork
    (.tip 108) (.tip 398)) (.tip 257)))) (.fork (.fork (.fork (.fork (.tip 16) (.tip 305)) (.fork
    (.tip 162) (.tip 461))) (.fork (.fork (.tip 88) (.tip 378)) (.fork (.tip 240) (.tip 530))))
    (.fork (.fork (.fork (.tip 51) (.tip 339)) (.fork (.tip 200) (.tip 498))) (.fork (.fork (.tip
    128) (.tip 420)) (.tip 273))))) (.fork (.fork (.fork (.fork (.fork (.tip 8) (.tip 297)) (.fork
    (.tip 154) (.tip 452))) (.fork (.fork (.tip 77) (.tip 368)) (.fork (.tip 230) (.tip 522))))
    (.fork (.fork (.fork (.tip 40) (.tip 329)) (.fork (.tip 191) (.tip 490))) (.fork (.fork (.tip
    118) (.tip 408)) (.tip 265)))) (.fork (.fork (.fork (.fork (.tip 24) (.tip 313)) (.fork (.tip
    171) (.tip 472))) (.fork (.fork (.tip 98) (.tip 388)) (.tip 249))) (.fork (.fork (.fork (.tip
    59) (.tip 349)) (.fork (.tip 211) (.tip 506))) (.fork (.fork (.tip 138) (.tip 431)) (.tip
    281)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 4) (.tip 293)) (.fork (.tip 150) (.tip
    447))) (.fork (.fork (.tip 72) (.tip 363)) (.fork (.tip 226) (.tip 518)))) (.fork (.fork (.fork
    (.tip 36) (.tip 325)) (.fork (.tip 185) (.tip 486))) (.fork (.fork (.tip 113) (.tip 404)) (.tip
    261)))) (.fork (.fork (.fork (.fork (.tip 20) (.tip 309)) (.fork (.tip 166) (.tip 467))) (.fork
    (.fork (.tip 93) (.tip 383)) (.tip 245))) (.fork (.fork (.fork (.tip 55) (.tip 343)) (.fork
    (.tip 206) (.tip 502))) (.fork (.fork (.tip 133) (.tip 425)) (.tip 277))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 12) (.tip 301)) (.fork (.tip 158) (.tip 457))) (.fork (.fork (.tip 82) (.tip
    373)) (.fork (.tip 235) (.tip 526)))) (.fork (.fork (.fork (.tip 46) (.tip 334)) (.fork (.tip
    196) (.tip 494))) (.fork (.fork (.tip 122) (.tip 414)) (.tip 269)))) (.fork (.fork (.fork (.fork
    (.tip 28) (.tip 317)) (.fork (.tip 176) (.tip 478))) (.fork (.fork (.tip 103) (.tip 393)) (.tip
    253))) (.fork (.fork (.fork (.tip 63) (.tip 354)) (.fork (.tip 216) (.tip 510))) (.fork (.fork
    (.tip 142) (.tip 436)) (.tip 285))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    2) (.tip 291)) (.fork (.tip 148) (.tip 444))) (.fork (.fork (.tip 69) (.tip 361)) (.fork (.tip
    224) (.tip 516)))) (.fork (.fork (.fork (.tip 34) (.tip 323)) (.fork (.tip 183) (.tip 484)))
    (.fork (.fork (.tip 110) (.tip 401)) (.tip 259)))) (.fork (.fork (.fork (.fork (.tip 18) (.tip
    307)) (.fork (.tip 164) (.tip 464))) (.fork (.fork (.tip 90) (.tip 381)) (.fork (.tip 242) (.tip
    532)))) (.fork (.fork (.fork (.tip 53) (.tip 341)) (.fork (.tip 203) (.tip 500))) (.fork (.fork
    (.tip 130) (.tip 422)) (.tip 275))))) (.fork (.fork (.fork (.fork (.fork (.tip 10) (.tip 299))
    (.fork (.tip 156) (.tip 455))) (.fork (.fork (.tip 80) (.tip 371)) (.fork (.tip 232) (.tip
    524)))) (.fork (.fork (.fork (.tip 43) (.tip 331)) (.fork (.tip 193) (.tip 492))) (.fork (.fork
    (.tip 120) (.tip 411)) (.tip 267)))) (.fork (.fork (.fork (.fork (.tip 26) (.tip 315)) (.fork
    (.tip 173) (.tip 475))) (.fork (.fork (.tip 100) (.tip 391)) (.tip 251))) (.fork (.fork (.fork
    (.tip 61) (.tip 351)) (.fork (.tip 213) (.tip 508))) (.fork (.fork (.tip 140) (.tip 433)) (.tip
    283)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip 295)) (.fork (.tip 152) (.tip
    449))) (.fork (.fork (.tip 75) (.tip 366)) (.fork (.tip 228) (.tip 520)))) (.fork (.fork (.fork
    (.tip 38) (.tip 327)) (.fork (.tip 188) (.tip 488))) (.fork (.fork (.tip 115) (.tip 406)) (.tip
    263)))) (.fork (.fork (.fork (.fork (.tip 22) (.tip 311)) (.fork (.tip 168) (.tip 469))) (.fork
    (.fork (.tip 95) (.tip 386)) (.tip 247))) (.fork (.fork (.fork (.tip 57) (.tip 346)) (.fork
    (.tip 209) (.tip 504))) (.fork (.fork (.tip 135) (.tip 428)) (.tip 279))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 14) (.tip 303)) (.fork (.tip 160) (.tip 459))) (.fork (.fork (.tip 85) (.tip
    376)) (.fork (.tip 237) (.tip 528)))) (.fork (.fork (.fork (.tip 49) (.tip 336)) (.fork (.tip
    198) (.tip 496))) (.fork (.fork (.tip 125) (.tip 417)) (.tip 271)))) (.fork (.fork (.fork (.fork
    (.tip 30) (.tip 319)) (.fork (.tip 179) (.tip 480))) (.fork (.fork (.tip 105) (.tip 396)) (.tip
    255))) (.fork (.fork (.fork (.tip 65) (.tip 357)) (.fork (.tip 219) (.tip 512))) (.fork (.fork
    (.tip 144) (.tip 439)) (.tip 287)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 1) (.tip 290)) (.fork (.tip 147) (.tip 443))) (.fork (.fork (.tip 68) (.tip 360)) (.fork
    (.tip 223) (.tip 515)))) (.fork (.fork (.fork (.tip 33) (.tip 322)) (.fork (.tip 182) (.tip
    483))) (.fork (.fork (.tip 109) (.tip 400)) (.tip 258)))) (.fork (.fork (.fork (.fork (.tip 17)
    (.tip 306)) (.fork (.tip 163) (.tip 463))) (.fork (.fork (.tip 89) (.tip 380)) (.fork (.tip 241)
    (.tip 531)))) (.fork (.fork (.fork (.tip 52) (.tip 340)) (.fork (.tip 202) (.tip 499))) (.fork
    (.fork (.tip 129) (.tip 421)) (.tip 274))))) (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip
    298)) (.fork (.tip 155) (.tip 454))) (.fork (.fork (.tip 79) (.tip 370)) (.fork (.tip 231) (.tip
    523)))) (.fork (.fork (.fork (.tip 42) (.tip 330)) (.fork (.tip 192) (.tip 491))) (.fork (.fork
    (.tip 119) (.tip 410)) (.tip 266)))) (.fork (.fork (.fork (.fork (.tip 25) (.tip 314)) (.fork
    (.tip 172) (.tip 474))) (.fork (.fork (.tip 99) (.tip 390)) (.tip 250))) (.fork (.fork (.fork
    (.tip 60) (.tip 350)) (.fork (.tip 212) (.tip 507))) (.fork (.fork (.tip 139) (.tip 432)) (.tip
    282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 5) (.tip 294)) (.fork (.tip 151) (.tip
    448))) (.fork (.fork (.tip 74) (.tip 365)) (.fork (.tip 227) (.tip 519)))) (.fork (.fork (.fork
    (.tip 37) (.tip 326)) (.fork (.tip 187) (.tip 487))) (.fork (.fork (.tip 114) (.tip 405)) (.tip
    262)))) (.fork (.fork (.fork (.fork (.tip 21) (.tip 310)) (.fork (.tip 167) (.tip 468))) (.fork
    (.fork (.tip 94) (.tip 385)) (.tip 246))) (.fork (.fork (.fork (.tip 56) (.tip 345)) (.fork
    (.tip 208) (.tip 503))) (.fork (.fork (.tip 134) (.tip 427)) (.tip 278))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 13) (.tip 302)) (.fork (.tip 159) (.tip 458))) (.fork (.fork (.tip 84) (.tip
    375)) (.fork (.tip 236) (.tip 527)))) (.fork (.fork (.fork (.tip 48) (.tip 335)) (.fork (.tip
    197) (.tip 495))) (.fork (.fork (.tip 124) (.tip 416)) (.tip 270)))) (.fork (.fork (.fork (.fork
    (.tip 29) (.tip 318)) (.fork (.tip 178) (.tip 479))) (.fork (.fork (.tip 104) (.tip 395)) (.tip
    254))) (.fork (.fork (.fork (.tip 64) (.tip 356)) (.fork (.tip 218) (.tip 511))) (.fork (.fork
    (.tip 143) (.tip 438)) (.tip 286))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    3) (.tip 292)) (.fork (.tip 149) (.tip 446))) (.fork (.fork (.tip 71) (.tip 362)) (.fork (.tip
    225) (.tip 517)))) (.fork (.fork (.fork (.tip 35) (.tip 324)) (.fork (.tip 184) (.tip 485)))
    (.fork (.fork (.tip 112) (.tip 403)) (.tip 260)))) (.fork (.fork (.fork (.fork (.tip 19) (.tip
    308)) (.fork (.tip 165) (.tip 466))) (.fork (.fork (.tip 92) (.tip 382)) (.fork (.tip 244) (.tip
    533)))) (.fork (.fork (.fork (.tip 54) (.tip 342)) (.fork (.tip 205) (.tip 501))) (.fork (.fork
    (.tip 132) (.tip 424)) (.tip 276))))) (.fork (.fork (.fork (.fork (.fork (.tip 11) (.tip 300))
    (.fork (.tip 157) (.tip 456))) (.fork (.fork (.tip 81) (.tip 372)) (.fork (.tip 234) (.tip
    525)))) (.fork (.fork (.fork (.tip 45) (.tip 333)) (.fork (.tip 195) (.tip 493))) (.fork (.fork
    (.tip 121) (.tip 413)) (.tip 268)))) (.fork (.fork (.fork (.fork (.tip 27) (.tip 316)) (.fork
    (.tip 175) (.tip 477))) (.fork (.fork (.tip 102) (.tip 392)) (.tip 252))) (.fork (.fork (.fork
    (.tip 62) (.tip 353)) (.fork (.tip 215) (.tip 509))) (.fork (.fork (.tip 141) (.tip 435)) (.tip
    284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 7) (.tip 296)) (.fork (.tip 153) (.tip
    451))) (.fork (.fork (.tip 76) (.tip 367)) (.fork (.tip 229) (.tip 521)))) (.fork (.fork (.fork
    (.tip 39) (.tip 328)) (.fork (.tip 190) (.tip 489))) (.fork (.fork (.tip 117) (.tip 407)) (.tip
    264)))) (.fork (.fork (.fork (.fork (.tip 23) (.tip 312)) (.fork (.tip 170) (.tip 471))) (.fork
    (.fork (.tip 97) (.tip 387)) (.tip 248))) (.fork (.fork (.fork (.tip 58) (.tip 348)) (.fork
    (.tip 210) (.tip 505))) (.fork (.fork (.tip 137) (.tip 430)) (.tip 280))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 15) (.tip 304)) (.fork (.tip 161) (.tip 460))) (.fork (.fork (.tip 87) (.tip
    377)) (.fork (.tip 239) (.tip 529)))) (.fork (.fork (.fork (.tip 50) (.tip 338)) (.fork (.tip
    199) (.tip 497))) (.fork (.fork (.tip 127) (.tip 419)) (.tip 272)))) (.fork (.fork (.fork (.fork
    (.tip 31) (.tip 320)) (.fork (.tip 180) (.tip 481))) (.fork (.fork (.tip 107) (.tip 397)) (.tip
    256))) (.fork (.fork (.fork (.tip 66) (.tip 358)) (.fork (.tip 220) (.tip 513))) (.fork (.fork
    (.tip 145) (.tip 441)) (.tip 288))))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 0) (.tip 7136)) (.tip 3568)) (.fork (.tip 1792) (.tip 5441))) (.fork (.fork (.tip
    976) (.tip 4592)) (.fork (.tip 2704) (.tip 6224)))) (.fork (.fork (.fork (.tip 512) (.tip 4080))
    (.fork (.tip 2272) (.tip 5840))) (.fork (.fork (.tip 1377) (.tip 5025)) (.fork (.tip 3104) (.tip
    6624))))) (.fork (.fork (.fork (.fork (.fork (.tip 256) (.tip 7392)) (.tip 3824)) (.fork (.tip
    2016) (.tip 5648))) (.fork (.fork (.tip 1184) (.tip 4832)) (.fork (.tip 2896) (.tip 6432))))
    (.fork (.fork (.fork (.tip 720) (.tip 4336)) (.fork (.tip 2496) (.tip 6032))) (.fork (.fork
    (.tip 1584) (.tip 5248)) (.fork (.tip 3328) (.tip 6880)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 128) (.tip 7264)) (.tip 3696)) (.fork (.tip 1889) (.tip 5552))) (.fork (.fork (.tip
    1088) (.tip 4720)) (.fork (.tip 2816) (.tip 6320)))) (.fork (.fork (.fork (.tip 640) (.tip
    4208)) (.fork (.tip 2400) (.tip 5936))) (.fork (.fork (.tip 1488) (.tip 5136)) (.fork (.tip
    3232) (.tip 6752))))) (.fork (.fork (.fork (.fork (.tip 384) (.tip 3952)) (.fork (.tip 2144)
    (.tip 5760))) (.fork (.fork (.tip 1280) (.tip 4929)) (.fork (.tip 3008) (.tip 6528)))) (.fork
    (.fork (.fork (.tip 848) (.tip 4464)) (.fork (.tip 2608) (.tip 6113))) (.fork (.fork (.tip 1696)
    (.tip 5344)) (.fork (.tip 3440) (.tip 7008))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 64) (.tip 7200)) (.tip 3632)) (.fork (.tip 1840) (.tip 5504))) (.fork (.fork (.tip
    1040) (.tip 4656)) (.fork (.tip 2752) (.tip 6272)))) (.fork (.fork (.fork (.tip 576) (.tip
    4144)) (.fork (.tip 2336) (.tip 5888))) (.fork (.fork (.tip 1440) (.tip 5072)) (.fork (.tip
    3168) (.tip 6688))))) (.fork (.fork (.fork (.fork (.fork (.tip 320) (.tip 7456)) (.tip 3888))
    (.fork (.tip 2080) (.tip 5696))) (.fork (.fork (.tip 1232) (.tip 4880)) (.fork (.tip 2960) (.tip
    6480)))) (.fork (.fork (.fork (.tip 784) (.tip 4400)) (.fork (.tip 2544) (.tip 6080))) (.fork
    (.fork (.tip 1633) (.tip 5296)) (.fork (.tip 3376) (.tip 6944)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 192) (.tip 7328)) (.tip 3760)) (.fork (.tip 1952) (.tip 5600))) (.fork
    (.fork (.tip 1136) (.tip 4769)) (.fork (.tip 2849) (.tip 6384)))) (.fork (.fork (.fork (.tip
    673) (.tip 4272)) (.fork (.tip 2448) (.tip 5984))) (.fork (.fork (.tip 1536) (.tip 5185)) (.fork
    (.tip 3280) (.tip 6816))))) (.fork (.fork (.fork (.fork (.tip 448) (.tip 4016)) (.fork (.tip
    2208) (.tip 5793))) (.fork (.fork (.tip 1328) (.tip 4976)) (.fork (.tip 3056) (.tip 6561))))
    (.fork (.fork (.fork (.tip 912) (.tip 4528)) (.fork (.tip 2656) (.tip 6176))) (.fork (.fork
    (.tip 1744) (.tip 5392)) (.fork (.tip 3504) (.tip 7072)))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 32) (.tip 7168)) (.tip 3600)) (.fork (.tip 1824) (.tip 5472)))
    (.fork (.fork (.tip 1008) (.tip 4624)) (.fork (.tip 2721) (.tip 6241)))) (.fork (.fork (.fork
    (.tip 544) (.tip 4112)) (.fork (.tip 2304) (.tip 5857))) (.fork (.fork (.tip 1408) (.tip 5056))
    (.fork (.tip 3136) (.tip 6656))))) (.fork (.fork (.fork (.fork (.fork (.tip 288) (.tip 7424))
    (.tip 3856)) (.fork (.tip 2048) (.tip 5665))) (.fork (.fork (.tip 1216) (.tip 4848)) (.fork
    (.tip 2928) (.tip 6448)))) (.fork (.fork (.fork (.tip 752) (.tip 4368)) (.fork (.tip 2512) (.tip
    6049))) (.fork (.fork (.tip 1616) (.tip 5264)) (.fork (.tip 3360) (.tip 6912)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 160) (.tip 7296)) (.tip 3728)) (.fork (.tip 1920) (.tip
    5569))) (.fork (.fork (.tip 1104) (.tip 4752)) (.fork (.tip 2832) (.tip 6352)))) (.fork (.fork
    (.fork (.tip 656) (.tip 4240)) (.fork (.tip 2416) (.tip 5953))) (.fork (.fork (.tip 1505) (.tip
    5168)) (.fork (.tip 3248) (.tip 6784))))) (.fork (.fork (.fork (.fork (.tip 416) (.tip 3984))
    (.fork (.tip 2176) (.tip 5776))) (.fork (.fork (.tip 1312) (.tip 4960)) (.fork (.tip 3024) (.tip
    6544)))) (.fork (.fork (.fork (.tip 880) (.tip 4496)) (.fork (.tip 2625) (.tip 6144))) (.fork
    (.fork (.tip 1728) (.tip 5376)) (.fork (.tip 3472) (.tip 7040))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 96) (.tip 7232)) (.tip 3664)) (.fork (.tip 1872) (.tip 5520))) (.fork
    (.fork (.tip 1057) (.tip 4688)) (.fork (.tip 2784) (.tip 6288)))) (.fork (.fork (.fork (.tip
    608) (.tip 4176)) (.fork (.tip 2368) (.tip 5920))) (.fork (.fork (.tip 1456) (.tip 5104)) (.fork
    (.tip 3200) (.tip 6720))))) (.fork (.fork (.fork (.fork (.tip 352) (.tip 3920)) (.fork (.tip
    2112) (.tip 5728))) (.fork (.fork (.tip 1249) (.tip 4912)) (.fork (.tip 2977) (.tip 6497))))
    (.fork (.fork (.fork (.tip 816) (.tip 4432)) (.fork (.tip 2576) (.tip 6096))) (.fork (.fork
    (.tip 1664) (.tip 5313)) (.fork (.tip 3408) (.tip 6976)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 224) (.tip 7360)) (.tip 3792)) (.fork (.tip 1984) (.tip 5632))) (.fork (.fork (.tip
    1153) (.tip 4800)) (.fork (.tip 2880) (.tip 6401)))) (.fork (.fork (.fork (.tip 704) (.tip
    4304)) (.fork (.tip 2465) (.tip 6000))) (.fork (.fork (.tip 1568) (.tip 5216)) (.fork (.tip
    3297) (.tip 6848))))) (.fork (.fork (.fork (.fork (.tip 480) (.tip 4048)) (.fork (.tip 2240)
    (.tip 5824))) (.fork (.fork (.tip 1360) (.tip 5008)) (.fork (.tip 3073) (.tip 6592)))) (.fork
    (.fork (.fork (.tip 944) (.tip 4560)) (.fork (.tip 2672) (.tip 6192))) (.fork (.fork (.tip 1761)
    (.tip 5424)) (.fork (.tip 3536) (.tip 7104))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 16) (.tip 7152)) (.tip 3584)) (.fork (.tip 1808) (.tip 5456))) (.fork
    (.fork (.tip 992) (.tip 4608)) (.fork (.tip 2720) (.tip 6240)))) (.fork (.fork (.fork (.tip 528)
    (.tip 4096)) (.fork (.tip 2288) (.tip 5856))) (.fork (.fork (.tip 1392) (.tip 5040)) (.fork
    (.tip 3120) (.tip 6640))))) (.fork (.fork (.fork (.fork (.fork (.tip 272) (.tip 7408)) (.tip
    3840)) (.fork (.tip 2032) (.tip 5664))) (.fork (.fork (.tip 1200) (.tip 4833)) (.fork (.tip
    2912) (.tip 6433)))) (.fork (.fork (.fork (.tip 736) (.tip 4352)) (.fork (.tip 2497) (.tip
    6048))) (.fork (.fork (.tip 1600) (.tip 5249)) (.fork (.tip 3344) (.tip 6896)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 144) (.tip 7280)) (.tip 3712)) (.fork (.tip 1904) (.tip
    5568))) (.fork (.fork (.tip 1089) (.tip 4736)) (.fork (.tip 2817) (.tip 6336)))) (.fork (.fork
    (.fork (.tip 641) (.tip 4224)) (.fork (.tip 2401) (.tip 5952))) (.fork (.fork (.tip 1504) (.tip
    5152)) (.fork (.tip 3233) (.tip 6768))))) (.fork (.fork (.fork (.fork (.tip 400) (.tip 3968))
    (.fork (.tip 2160) (.tip 5761))) (.fork (.fork (.tip 1296) (.tip 4944)) (.fork (.tip 3009) (.tip
    6529)))) (.fork (.fork (.fork (.tip 864) (.tip 4480)) (.fork (.tip 2624) (.tip 6128))) (.fork
    (.fork (.tip 1712) (.tip 5360)) (.fork (.tip 3456) (.tip 7024))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 80) (.tip 7216)) (.tip 3648)) (.fork (.tip 1856) (.tip 5505))) (.fork
    (.fork (.tip 1056) (.tip 4672)) (.fork (.tip 2768) (.tip 6273)))) (.fork (.fork (.fork (.tip
    592) (.tip 4160)) (.fork (.tip 2352) (.tip 5904))) (.fork (.fork (.tip 1441) (.tip 5088)) (.fork
    (.tip 3184) (.tip 6704))))) (.fork (.fork (.fork (.fork (.fork (.tip 336) (.tip 7472)) (.tip
    3904)) (.fork (.tip 2096) (.tip 5712))) (.fork (.fork (.tip 1248) (.tip 4896)) (.fork (.tip
    2976) (.tip 6496)))) (.fork (.fork (.fork (.tip 800) (.tip 4416)) (.fork (.tip 2560) (.tip
    6081))) (.fork (.fork (.tip 1648) (.tip 5312)) (.fork (.tip 3392) (.tip 6960)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 208) (.tip 7344)) (.tip 3776)) (.fork (.tip 1968) (.tip
    5616))) (.fork (.fork (.tip 1152) (.tip 4784)) (.fork (.tip 2864) (.tip 6400)))) (.fork (.fork
    (.fork (.tip 688) (.tip 4288)) (.fork (.tip 2464) (.tip 5985))) (.fork (.fork (.tip 1552) (.tip
    5200)) (.fork (.tip 3296) (.tip 6832))))) (.fork (.fork (.fork (.fork (.tip 464) (.tip 4032))
    (.fork (.tip 2224) (.tip 5808))) (.fork (.fork (.tip 1344) (.tip 4992)) (.fork (.tip 3072) (.tip
    6576)))) (.fork (.fork (.fork (.tip 928) (.tip 4544)) (.fork (.tip 2657) (.tip 6177))) (.fork
    (.fork (.tip 1760) (.tip 5408)) (.fork (.tip 3520) (.tip 7088)))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 48) (.tip 7184)) (.tip 3616)) (.fork (.tip 1825) (.tip
    5488))) (.fork (.fork (.tip 1024) (.tip 4640)) (.fork (.tip 2736) (.tip 6256)))) (.fork (.fork
    (.fork (.tip 560) (.tip 4128)) (.fork (.tip 2320) (.tip 5872))) (.fork (.fork (.tip 1424) (.tip
    5057)) (.fork (.tip 3152) (.tip 6672))))) (.fork (.fork (.fork (.fork (.fork (.tip 304) (.tip
    7440)) (.tip 3872)) (.fork (.tip 2064) (.tip 5680))) (.fork (.fork (.tip 1217) (.tip 4864))
    (.fork (.tip 2944) (.tip 6464)))) (.fork (.fork (.fork (.tip 768) (.tip 4384)) (.fork (.tip
    2528) (.tip 6064))) (.fork (.fork (.tip 1632) (.tip 5280)) (.fork (.tip 3361) (.tip 6928))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 176) (.tip 7312)) (.tip 3744)) (.fork (.tip
    1936) (.tip 5584))) (.fork (.fork (.tip 1120) (.tip 4768)) (.fork (.tip 2848) (.tip 6368))))
    (.fork (.fork (.fork (.tip 672) (.tip 4256)) (.fork (.tip 2432) (.tip 5968))) (.fork (.fork
    (.tip 1520) (.tip 5184)) (.fork (.tip 3264) (.tip 6800))))) (.fork (.fork (.fork (.fork (.tip
    432) (.tip 4000)) (.fork (.tip 2192) (.tip 5792))) (.fork (.fork (.tip 1313) (.tip 4961)) (.fork
    (.tip 3040) (.tip 6560)))) (.fork (.fork (.fork (.tip 896) (.tip 4512)) (.fork (.tip 2640) (.tip
    6160))) (.fork (.fork (.tip 1729) (.tip 5377)) (.fork (.tip 3488) (.tip 7056))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 112) (.tip 7248)) (.tip 3680)) (.fork (.tip
    1888) (.tip 5536))) (.fork (.fork (.tip 1072) (.tip 4704)) (.fork (.tip 2800) (.tip 6304))))
    (.fork (.fork (.fork (.tip 624) (.tip 4192)) (.fork (.tip 2384) (.tip 5921))) (.fork (.fork
    (.tip 1472) (.tip 5120)) (.fork (.tip 3216) (.tip 6736))))) (.fork (.fork (.fork (.fork (.tip
    368) (.tip 3936)) (.fork (.tip 2128) (.tip 5744))) (.fork (.fork (.tip 1264) (.tip 4928)) (.fork
    (.tip 2992) (.tip 6512)))) (.fork (.fork (.fork (.tip 832) (.tip 4448)) (.fork (.tip 2592) (.tip
    6112))) (.fork (.fork (.tip 1680) (.tip 5328)) (.fork (.tip 3424) (.tip 6992)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 240) (.tip 7376)) (.tip 3808)) (.fork (.tip 2000) (.tip
    5633))) (.fork (.fork (.tip 1168) (.tip 4816)) (.fork (.tip 2881) (.tip 6416)))) (.fork (.fork
    (.fork (.tip 705) (.tip 4320)) (.fork (.tip 2480) (.tip 6016))) (.fork (.fork (.tip 1569) (.tip
    5232)) (.fork (.tip 3312) (.tip 6864))))) (.fork (.fork (.fork (.fork (.tip 496) (.tip 4064))
    (.fork (.tip 2256) (.tip 5825))) (.fork (.fork (.tip 1376) (.tip 5024)) (.fork (.tip 3088) (.tip
    6608)))) (.fork (.fork (.fork (.tip 960) (.tip 4576)) (.fork (.tip 2688) (.tip 6208))) (.fork
    (.fork (.tip 1776) (.tip 5440)) (.fork (.tip 3552) (.tip 7120)))))))))) σ)
  numSlots := 534
  kept := Store.get step14Kept
  numPivots := 132
  pivot := Store.get step14Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 0) (.tip 19)) (.tip 357)) (.fork (.tip 145) (.tip 341))) (.fork (.fork (.tip 123)
    (.tip 522)) (.fork (.tip 279) (.tip 639)))) (.fork (.fork (.fork (.tip 346) (.tip 450)) (.fork
    (.tip 228) (.tip 92))) (.fork (.fork (.tip 224) (.tip 209)) (.fork (.tip 306) (.tip 356)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 30) (.tip 798)) (.tip 402)) (.fork (.tip 190) (.tip
    212))) (.fork (.fork (.tip 138) (.tip 286)) (.fork (.tip 200) (.tip 370)))) (.fork (.fork (.fork
    (.tip 125) (.tip 489)) (.fork (.tip 382) (.tip 624))) (.fork (.fork (.tip 140) (.tip 169))
    (.fork (.tip 49) (.tip 106)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 774))
    (.tip 381)) (.fork (.tip 41) (.tip 606))) (.fork (.fork (.tip 313) (.tip 546)) (.fork (.tip 76)
    (.tip 645)))) (.fork (.fork (.fork (.tip 97) (.tip 471)) (.fork (.tip 316) (.tip 251))) (.fork
    (.fork (.tip 162) (.tip 585)) (.fork (.tip 280) (.tip 690))))) (.fork (.fork (.fork (.fork (.tip
    48) (.tip 426)) (.fork (.tip 274) (.tip 343))) (.fork (.fork (.tip 150) (.tip 320)) (.fork (.tip
    235) (.tip 373)))) (.fork (.fork (.fork (.tip 108) (.tip 507)) (.fork (.tip 267) (.tip 20)))
    (.fork (.fork (.tip 70) (.tip 244)) (.fork (.tip 339) (.tip 732))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 25) (.tip 762)) (.tip 369)) (.fork (.tip 56) (.tip 175)))
    (.fork (.fork (.tip 132) (.tip 534)) (.fork (.tip 386) (.tip 367)))) (.fork (.fork (.fork (.tip
    75) (.tip 462)) (.fork (.tip 154) (.tip 301))) (.fork (.fork (.tip 358) (.tip 218)) (.fork (.tip
    202) (.tip 681))))) (.fork (.fork (.fork (.fork (.fork (.tip 39) (.tip 52)) (.tip 414)) (.fork
    (.tip 115) (.tip 178))) (.fork (.fork (.tip 144) (.tip 561)) (.fork (.tip 300) (.tip 660))))
    (.fork (.fork (.fork (.tip 96) (.tip 501)) (.fork (.tip 255) (.tip 34))) (.fork (.fork (.tip
    188) (.tip 594)) (.fork (.tip 104) (.tip 720)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 67) (.tip 786)) (.tip 393)) (.fork (.tip 43) (.tip 609))) (.fork (.fork (.tip 135) (.tip
    158)) (.fork (.tip 26) (.tip 654)))) (.fork (.fork (.fork (.tip 68) (.tip 477)) (.fork (.tip
    249) (.tip 10))) (.fork (.fork (.tip 268) (.tip 350)) (.fork (.tip 327) (.tip 328))))) (.fork
    (.fork (.fork (.fork (.tip 57) (.tip 438)) (.fork (.tip 219) (.tip 299))) (.fork (.fork (.tip
    380) (.tip 392)) (.fork (.tip 303) (.tip 203)))) (.fork (.fork (.fork (.tip 114) (.tip 516))
    (.fork (.tip 196) (.tip 307))) (.fork (.fork (.tip 143) (.tip 86)) (.fork (.tip 345) (.tip
    64)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 7) (.tip 756)) (.tip
    363)) (.fork (.tip 55) (.tip 295))) (.fork (.fork (.tip 129) (.tip 528)) (.fork (.tip 128) (.tip
    74)))) (.fork (.fork (.fork (.tip 69) (.tip 456)) (.fork (.tip 151) (.tip 53))) (.fork (.fork
    (.tip 226) (.tip 217)) (.fork (.tip 312) (.tip 675))))) (.fork (.fork (.fork (.fork (.fork (.tip
    37) (.tip 365)) (.tip 408)) (.fork (.tip 198) (.tip 164))) (.fork (.fork (.tip 385) (.tip 287))
    (.fork (.tip 297) (.tip 371)))) (.fork (.fork (.fork (.tip 90) (.tip 495)) (.fork (.tip 383)
    (.tip 62))) (.fork (.fork (.tip 168) (.tip 170)) (.fork (.tip 103) (.tip 714)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 28) (.tip 780)) (.tip 387)) (.fork (.tip 183) (.tip 248)))
    (.fork (.fork (.tip 314) (.tip 552)) (.fork (.tip 77) (.tip 651)))) (.fork (.fork (.fork (.tip
    98) (.tip 474)) (.fork (.tip 317) (.tip 329))) (.fork (.fork (.tip 134) (.tip 588)) (.fork (.tip
    281) (.tip 696))))) (.fork (.fork (.fork (.fork (.tip 121) (.tip 432)) (.fork (.tip 213) (.tip
    344))) (.fork (.fork (.tip 379) (.tip 391)) (.fork (.tip 236) (.tip 374)))) (.fork (.fork (.fork
    (.tip 111) (.tip 513)) (.fork (.tip 263) (.tip 627))) (.fork (.fork (.tip 142) (.tip 85)) (.fork
    (.tip 342) (.tip 738))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 46) (.tip
    768)) (.tip 375)) (.fork (.tip 180) (.tip 176))) (.fork (.fork (.tip 122) (.tip 540)) (.fork
    (.tip 288) (.tip 368)))) (.fork (.fork (.fork (.tip 81) (.tip 468)) (.fork (.tip 240) (.tip
    250))) (.fork (.fork (.tip 359) (.tip 582)) (.fork (.tip 321) (.tip 376))))) (.fork (.fork
    (.fork (.fork (.tip 109) (.tip 420)) (.fork (.tip 148) (.tip 298))) (.fork (.fork (.tip 347)
    (.tip 567)) (.fork (.tip 38) (.tip 152)))) (.fork (.fork (.fork (.tip 102) (.tip 504)) (.fork
    (.tip 261) (.tip 35))) (.fork (.fork (.tip 271) (.tip 293)) (.fork (.tip 336) (.tip 726))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 94) (.tip 792)) (.tip 399)) (.fork (.tip 73)
    (.tip 211))) (.fork (.fork (.tip 221) (.tip 555)) (.fork (.tip 199) (.tip 260)))) (.fork (.fork
    (.fork (.tip 124) (.tip 483)) (.fork (.tip 149) (.tip 11))) (.fork (.fork (.tip 139) (.tip 289))
    (.fork (.tip 83) (.tip 705))))) (.fork (.fork (.fork (.fork (.tip 331) (.tip 444)) (.fork (.tip
    337) (.tip 91))) (.fork (.fork (.tip 156) (.tip 576)) (.fork (.tip 80) (.tip 666)))) (.fork
    (.fork (.fork (.tip 120) (.tip 519)) (.fork (.tip 273) (.tip 633))) (.fork (.fork (.tip 71)
    (.tip 600)) (.fork (.tip 351) (.tip 747))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 3) (.tip 753)) (.tip 360)) (.fork (.tip 177) (.tip 305))) (.fork
    (.fork (.tip 126) (.tip 525)) (.fork (.tip 22) (.tip 256)))) (.fork (.fork (.fork (.tip 66)
    (.tip 453)) (.fork (.tip 231) (.tip 13))) (.fork (.fork (.tip 335) (.tip 239)) (.fork (.tip 309)
    (.tip 672))))) (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip 801)) (.tip 405)) (.fork (.tip
    195) (.tip 214))) (.fork (.fork (.tip 141) (.tip 161)) (.fork (.tip 294) (.tip 182)))) (.fork
    (.fork (.fork (.tip 87) (.tip 492)) (.fork (.tip 275) (.tip 31))) (.fork (.fork (.tip 187) (.tip
    290)) (.fork (.tip 330) (.tip 711)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 18)
    (.tip 777)) (.tip 384)) (.fork (.tip 2) (.tip 88))) (.fork (.fork (.tip 131) (.tip 549)) (.fork
    (.tip 8) (.tip 648)))) (.fork (.fork (.fork (.tip 29) (.tip 197)) (.fork (.tip 116) (.tip 253)))
    (.fork (.fork (.tip 136) (.tip 349)) (.fork (.tip 110) (.tip 693))))) (.fork (.fork (.fork
    (.fork (.tip 51) (.tip 429)) (.fork (.tip 210) (.tip 179))) (.fork (.fork (.tip 153) (.tip 570))
    (.fork (.tip 59) (.tip 155)))) (.fork (.fork (.fork (.tip 262) (.tip 510)) (.fork (.tip 193)
    (.tip 5))) (.fork (.fork (.tip 174) (.tip 597)) (.fork (.tip 160) (.tip 735))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip 765)) (.tip 372)) (.fork (.tip 40) (.tip
    296))) (.fork (.fork (.tip 310) (.tip 537)) (.fork (.tip 285) (.tip 191)))) (.fork (.fork (.fork
    (.tip 78) (.tip 465)) (.fork (.tip 237) (.tip 621))) (.fork (.fork (.tip 227) (.tip 579)) (.fork
    (.tip 318) (.tip 684))))) (.fork (.fork (.fork (.fork (.fork (.tip 42) (.tip 807)) (.tip 417))
    (.fork (.tip 204) (.tip 615))) (.fork (.fork (.tip 394) (.tip 564)) (.fork (.tip 232) (.tip
    355)))) (.fork (.fork (.fork (.tip 99) (.tip 308)) (.fork (.tip 258) (.tip 65))) (.fork (.fork
    (.tip 113) (.tip 172)) (.fork (.tip 333) (.tip 723)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 24) (.tip 789)) (.tip 396)) (.fork (.tip 189) (.tip 612))) (.fork (.fork (.tip 265)
    (.tip 284)) (.fork (.tip 230) (.tip 388)))) (.fork (.fork (.fork (.tip 185) (.tip 480)) (.fork
    (.tip 361) (.tip 107))) (.fork (.fork (.tip 165) (.tip 353)) (.fork (.tip 205) (.tip 702)))))
    (.fork (.fork (.fork (.fork (.tip 60) (.tip 441)) (.fork (.tip 222) (.tip 323))) (.fork (.fork
    (.tip 223) (.tip 573)) (.fork (.tip 277) (.tip 326)))) (.fork (.fork (.fork (.tip 117) (.tip
    163)) (.fork (.tip 101) (.tip 44))) (.fork (.fork (.tip 16) (.tip 340)) (.fork (.tip 348) (.tip
    744)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip 759)) (.tip
    366)) (.fork (.tip 146) (.tip 603))) (.fork (.fork (.tip 130) (.tip 531)) (.fork (.tip 282)
    (.tip 642)))) (.fork (.fork (.fork (.tip 72) (.tip 459)) (.fork (.tip 234) (.tip 14))) (.fork
    (.fork (.tip 159) (.tip 242)) (.fork (.tip 315) (.tip 678))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 36) (.tip 804)) (.tip 411)) (.fork (.tip 201) (.tip 215))) (.fork (.fork (.tip 332)
    (.tip 319)) (.fork (.tip 58) (.tip 657)))) (.fork (.fork (.fork (.tip 93) (.tip 498)) (.fork
    (.tip 252) (.tip 32))) (.fork (.fork (.tip 112) (.tip 292)) (.fork (.tip 50) (.tip 717))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 21) (.tip 783)) (.tip 390)) (.fork (.tip 186)
    (.tip 89))) (.fork (.fork (.tip 220) (.tip 283)) (.fork (.tip 229) (.tip 181)))) (.fork (.fork
    (.fork (.tip 184) (.tip 23)) (.fork (.tip 246) (.tip 254))) (.fork (.fork (.tip 137) (.tip 352))
    (.fork (.tip 82) (.tip 699))))) (.fork (.fork (.fork (.fork (.tip 54) (.tip 435)) (.fork (.tip
    216) (.tip 322))) (.fork (.fork (.tip 338) (.tip 377)) (.fork (.tip 79) (.tip 325)))) (.fork
    (.fork (.fork (.tip 100) (.tip 118)) (.fork (.tip 270) (.tip 630))) (.fork (.fork (.tip 272)
    (.tip 245)) (.fork (.tip 208) (.tip 741))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 12) (.tip 771)) (.tip 378)) (.fork (.tip 1) (.tip 247))) (.fork (.fork (.tip 311) (.tip
    543)) (.fork (.tip 291) (.tip 259)))) (.fork (.fork (.fork (.tip 84) (.tip 194)) (.fork (.tip
    243) (.tip 302))) (.fork (.fork (.tip 133) (.tip 241)) (.fork (.tip 324) (.tip 687))))) (.fork
    (.fork (.fork (.fork (.tip 45) (.tip 423)) (.fork (.tip 207) (.tip 618))) (.fork (.fork (.tip
    147) (.tip 364)) (.fork (.tip 233) (.tip 663)))) (.fork (.fork (.fork (.tip 105) (.tip 257))
    (.fork (.tip 264) (.tip 4))) (.fork (.fork (.tip 171) (.tip 173)) (.fork (.tip 157) (.tip
    729)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 27) (.tip 795)) (.tip 395)) (.fork
    (.tip 192) (.tip 119))) (.fork (.fork (.tip 266) (.tip 558)) (.fork (.tip 47) (.tip 389))))
    (.fork (.fork (.fork (.tip 95) (.tip 486)) (.fork (.tip 362) (.tip 61))) (.fork (.fork (.tip
    269) (.tip 591)) (.fork (.tip 206) (.tip 708))))) (.fork (.fork (.fork (.fork (.tip 63) (.tip
    447)) (.fork (.tip 225) (.tip 167))) (.fork (.fork (.tip 334) (.tip 238)) (.fork (.tip 278)
    (.tip 669)))) (.fork (.fork (.fork (.tip 127) (.tip 166)) (.fork (.tip 276) (.tip 636))) (.fork
    (.fork (.tip 17) (.tip 304)) (.fork (.tip 354) (.tip 750)))))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x1f3a60e273718c2f2acc7211270010])) (.tip ([0x1f3a60e333718c272abc71c1284010]))) (.fork
    (.tip ([0x1f3a60e273718c332abc71c1284010])) (.tip ([0x1f3a60e1c3718c332abc721129c010])))) (.fork
    (.fork (.tip ([0x1f3a60e333718c2f2a9c71c1284010])) (.tip ([0x1f3a60e4636bcc332a70721129c010])))
    (.fork (.tip ([0x1f3a60e2f3670c332a9c7211318010])) (.tip
    ([0x1f3a60e4636ccc2f2a8471c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x1f3a60e3336bcc462a9c71c1284010])) (.tip ([0x1f3a60e2f3718c332a8471c129c010]))) (.fork (.tip
    ([0x1f3a60e1c3718c332abc7271284010])) (.tip ([0x1f3a60e213718c332abc71c129c010])))) (.fork
    (.fork (.tip ([0x1f3a60e1c3718c2f2a9c7331284010])) (.tip ([0x1f3a60e463670c2f2a84733129c010])))
    (.tip ([0x1f3a60e333684c2f2a9c71c1318010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1f3a60e333718c2f2a9c7211270010])) (.tip ([0x1f3a60e2f3718c332a70721129c010]))) (.fork (.tip
    ([0x1f3a60e4636bcc332a9c7211270010])) (.tip ([0x1f3a60e463670c332abc721129c010])))) (.fork
    (.fork (.tip ([0x1f3a60e333718c1c2a9c72f1284010])) (.tip ([0x1f3a60e2f3670c332a9c7211318010])))
    (.fork (.tip ([0x1f3a60e273718c332abc7211270010])) (.tip
    ([0x1f3a60e4636ccc1c2abc721129c010]))))) (.fork (.fork (.fork (.tip
    ([0x1f3a60e4636ccc2f2a707271284010])) (.tip ([0x1f3a60e1c3718c332abc721129c010]))) (.fork (.tip
    ([0x1f3a60e463670c2f2acc721129c010])) (.tip ([0x1f3a60e213718c332a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x1f3a60e2f3718c332a9c71c1284010])) (.tip ([0x1f3a60e1c3718c212abc733129c010])))
    (.tip ([0x1f3a60e333718c2f2a9c71c1284010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1f3a60e273718c2f2acc71c1284010])) (.tip ([0x1f3a60e33369cc462abc71c1284010]))) (.fork (.tip
    ([0x1f3a60e333718c2f2a9c71c1284010])) (.tip ([0x1f3a60e463670c332abc721129c010])))) (.fork
    (.fork (.tip ([0x1f3a60e2f3670c332a9c7461284010])) (.tip ([0x1f3a60e463670c2f2a9c72112cc010])))
    (.fork (.tip ([0x1f3a60e1c3718c272abc72112cc010])) (.tip
    ([0x1f3a60e333684c462abc71c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x1f3a60e463670c2f2acc7271284010])) (.tip ([0x1f3a60e1c3718c2f2acc721129c010]))) (.fork (.tip
    ([0x1f3a60e333718c1c2abc7271284010])) (.tip ([0x1f3a60e4636ccc212abc71c129c010])))) (.fork
    (.fork (.tip ([0x1f3a60e1c3718c332a9c72f1284010])) (.tip ([0x1f3a60e463670c332a8472f129c010])))
    (.tip ([0x1f3a60e2f3718c332a9c71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1f3a60e333718c2f2a9c71c1284010])) (.tip ([0x1f3a60e333718c2f2a8471c129c010]))) (.fork (.tip
    ([0x1f3a60e333718c1c2abc7271284010])) (.tip ([0x1f3a60e333670c462a9c72112bc010])))) (.fork
    (.fork (.tip ([0x1f3a60e333718c272abc71c1284010])) (.tip ([0x1f3a60e333670c462a9c72112bc010])))
    (.tip ([0x1f3a60e333684c2f2b1871c129c010])))) (.fork (.fork (.fork (.tip
    ([0x1f3a60e3336bcc462a707271284010])) (.tip ([0x1f3a60e2f3718c332a70721129c010]))) (.fork (.tip
    ([0x1f3a60e333718c2f2a9c7211270010])) (.tip ([0x1f3a60e4636ccc212a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x1f3a60e273718c332abc7211270010])) (.tip ([0x1f3a60e1c3718c212a9c73312bc010])))
    (.tip ([0x1f3a60e333684c272abc71c1318010]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1f3a60e33369cc2f2b187211270010])) (.tip ([0x1f3a60e273718c332abc71c1284010]))) (.fork (.tip
    ([0x1f3a60e33369cc462abc71c1284010])) (.tip ([0x1f3a60e333718c1c2abc721129c010])))) (.fork
    (.fork (.tip ([0x1f3a60e333670c2f2a9c7461284010])) (.tip ([0x1f3a60e463670c332abc721129c010])))
    (.fork (.tip ([0x1f3a60e4636ccc2f2a9c7211270010])) (.tip
    ([0x1f3a60e213718c332abc71c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x1f3a60e4636ccc272abc71c1284010])) (.tip ([0x1f3a60e4636bcc332a8471c129c010]))) (.fork (.tip
    ([0x1f3a60e463670c332abc7271284010])) (.tip ([0x1f3a60e333684c462abc71c129c010])))) (.fork
    (.fork (.tip ([0x1f3a60e333718c2f2a9c71c1284010])) (.tip ([0x1f3a60e1c3718c332a8472f129c010])))
    (.tip ([0x1f3a60e333718c2f2a9c71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1f3a60e333718c272abc7211270010])) (.tip ([0x1f3a60e4636bcc332a70721129c010]))) (.fork (.tip
    ([0x1f3a60e1c3718c332abc7271284010])) (.tip ([0x1f3a60e1c3718c332a9c72112bc010])))) (.fork
    (.fork (.tip ([0x1f3a60e1c3718c272abc7331284010])) (.tip ([0x1f3a60e463670c332a9c72112bc010])))
    (.tip ([0x1f3a60e213718c2f2acc71c129c010])))) (.fork (.fork (.fork (.tip
    ([0x1f3a60e333718c2f2a707271284010])) (.tip ([0x1f3a60e463670c332abc721129c010]))) (.fork (.tip
    ([0x1f3a60e2f3670c332b18721129c010])) (.tip ([0x1f3a60e333718c212a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x1f3a60e333718c1c2a9c72f1284010])) (.tip ([0x1f3a60e333670c212abc746129c010])))
    (.tip ([0x1f3a60e213718c272abc71c12cc010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1f3a60e33369cc2f2b1871c1284010])) (.tip ([0x1f3a60e333718c2f2a70721129c010]))) (.fork (.tip
    ([0x1f3a60e4636bcc332a9c71c1284010])) (.tip ([0x1f3a60e1c3718c332abc721129c010])))) (.fork
    (.fork (.tip ([0x1f3a60e463670c332a9c72f1284010])) (.tip ([0x1f3a60e333670c2f2a9c7211318010])))
    (.fork (.tip ([0x1f3a60e333718c272abc7211270010])) (.tip
    ([0x1f3a60e463684c332abc71c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x1f3a60e2f3670c332b187271284010])) (.tip ([0x1f3a60e333718c2f2a70721129c010]))) (.fork (.tip
    ([0x1f3a60e4636ccc1c2a9c72f1284010])) (.tip ([0x1f3a60e463684c332abc71c129c010])))) (.fork
    (.fork (.tip ([0x1f3a60e463670c332a9c72f1284010])) (.tip ([0x1f3a60e2f3670c332a84746129c010])))
    (.tip ([0x1f3a60e4636bcc332a9c71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1f3a60e2f3718c332a9c71c1284010])) (.tip ([0x1f3a60e333718c2f2a8471c129c010]))) (.fork (.tip
    ([0x1f3a60e463670c332abc7271284010])) (.tip ([0x1f3a60e333718c1c2a9c72112bc010])))) (.fork
    (.fork (.tip ([0x1f3a60e273718c332abc71c1284010])) (.tip ([0x1f3a60e463670c332a9c72112bc010])))
    (.tip ([0x1f3a60e213718c2f2a9c71c12cc010])))) (.fork (.fork (.fork (.tip
    ([0x1f3a60e3336bcc462a707271284010])) (.tip ([0x1f3a60e463670c332abc721129c010]))) (.fork (.tip
    ([0x1f3a60e333670c2f2a9c7211318010])) (.tip ([0x1f3a60e463684c332a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x1f3a60e33369cc462abc7211270010])) (.tip ([0x1f3a60e333670c212a9c74612bc010])))
    (.tip ([0x1f3a60e333718c272abc71c1284010])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1f3a60e46369cc2f2acc7211270010])) (.tip ([0x1f3a60e333718c272abc71c1284010])))
    (.fork (.tip ([0x1f3a60e46369cc332abc71c1284010])) (.tip ([0x1f3a60e463670c332abc721129c010]))))
    (.fork (.fork (.tip ([0x1f3a60e463670c2f2a9c7331284010])) (.tip
    ([0x1f3a60e1c3718c332abc721129c010]))) (.fork (.tip ([0x1f3a60e333718c2f2a9c7211270010])) (.tip
    ([0x1f3a60e4636bcc332a8471c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x1f3a60e333718c272abc71c1284010])) (.tip ([0x1f3a60e333718c2f2a8471c129c010]))) (.fork (.tip
    ([0x1f3a60e333718c1c2abc7271284010])) (.tip ([0x1f3a60e463684c332abc71c129c010])))) (.fork
    (.fork (.tip ([0x1f3a60e463670c2f2a9c7331284010])) (.tip ([0x1f3a60e333670c2f2a84746129c010])))
    (.tip ([0x1f3a60e2f3684c332a9c71c1318010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1f3a60e4636ccc2f2a9c7211270010])) (.tip ([0x1f3a60e333718c2f2a70721129c010]))) (.fork (.tip
    ([0x1f3a60e3336bcc462a9c7211270010])) (.tip ([0x1f3a60e333670c462abc721129c010])))) (.fork
    (.fork (.tip ([0x1f3a60e463670c332a9c72f1284010])) (.tip ([0x1f3a60e1c3718c332a9c72112bc010])))
    (.fork (.tip ([0x1f3a60e273670c332abc7211318010])) (.tip
    ([0x1f3a60e4636ccc1c2a8472f129c010]))))) (.fork (.fork (.fork (.tip
    ([0x1f3a60e2f3718c332a707271284010])) (.tip ([0x1f3a60e333718c1c2abc721129c010]))) (.fork (.tip
    ([0x1f3a60e333670c2f2b18721129c010])) (.tip ([0x1f3a60e463684c332a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x1f3a60e2f3670c332a9c7461284010])) (.tip ([0x1f3a60e463670c212abc733129c010])))
    (.tip ([0x1f3a60e3336bcc462a9c71c1284010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1f3a60e46369cc2f2acc71c1284010])) (.tip ([0x1f3a60e33369cc462abc71c1284010]))) (.fork (.tip
    ([0x1f3a60e4636ccc2f2a9c71c1284010])) (.tip ([0x1f3a60e4636ccc1c2abc721129c010])))) (.fork
    (.fork (.tip ([0x1f3a60e1c3718c332a9c72f1284010])) (.tip ([0x1f3a60e333718c2f2a9c7211270010])))
    (.fork (.tip ([0x1f3a60e463670c272abc72112cc010])) (.tip
    ([0x1f3a60e333718c212abc71c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x1f3a60e333670c2f2b187271284010])) (.tip ([0x1f3a60e463670c2f2acc721129c010]))) (.fork (.tip
    ([0x1f3a60e333670c462abc7271284010])) (.tip ([0x1f3a60e333718c212abc71c129c010])))) (.fork
    (.fork (.tip ([0x1f3a60e333718c1c2a9c72f1284010])) (.tip ([0x1f3a60e333670c462a8472f129c010])))
    (.tip ([0x1f3a60e333718c2f2a9c71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1f3a60e4636ccc2f2a9c71c1284010])) (.tip ([0x1f3a60e4636ccc2f2a8471c129c010]))) (.fork (.tip
    ([0x1f3a60e333670c462abc7271284010])) (.tip ([0x1f3a60e463670c332a9c72112bc010])))) (.fork
    (.fork (.tip ([0x1f3a60e333670c272abc7461284010])) (.tip ([0x1f3a60e1c3718c332a9c72112bc010])))
    (.tip ([0x1f3a60e2f3684c332b1871c129c010])))) (.fork (.fork (.fork (.tip
    ([0x1f3a60e333718c2f2a707271284010])) (.tip ([0x1f3a60e2f3670c332b18721129c010]))) (.fork (.tip
    ([0x1f3a60e463670c2f2a9c72112cc010])) (.tip ([0x1f3a60e333718c212a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x1f3a60e46369cc332abc7211270010])) (.tip ([0x1f3a60e463670c212a9c73312bc010])))
    (.tip ([0x1f3a60e273684c332abc71c1318010]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1f3a60e2f369cc332b187211270010])) (.tip ([0x1f3a60e46369cc332abc71c1284010]))) (.fork (.tip
    ([0x1f3a60e46369cc332abc71c1284010])) (.tip ([0x1f3a60e333670c462abc721129c010])))) (.fork
    (.fork (.tip ([0x1f3a60e2f3718c332a9c71c1284010])) (.tip ([0x1f3a60e1c3718c2f2a9c72112cc010])))
    (.fork (.tip ([0x1f3a60e4636bcc332a9c7211270010])) (.tip
    ([0x1f3a60e463684c332abc71c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x1f3a60e1c3718c2f2acc7271284010])) (.tip ([0x1f3a60e3336bcc462a8471c129c010]))) (.fork (.tip
    ([0x1f3a60e333670c462abc7271284010])) (.tip ([0x1f3a60e333718c212abc71c129c010])))) (.fork
    (.fork (.tip ([0x1f3a60e333670c2f2a9c7461284010])) (.tip ([0x1f3a60e333718c1c2a8472f129c010])))
    (.tip ([0x1f3a60e4636ccc2f2a9c71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1f3a60e4636ccc272abc7211270010])) (.tip ([0x1f3a60e3336bcc462a70721129c010]))) (.fork (.tip
    ([0x1f3a60e463670c332abc7271284010])) (.tip ([0x1f3a60e463670c332a9c72112bc010])))) (.fork
    (.fork (.tip ([0x1f3a60e463670c272abc7331284010])) (.tip ([0x1f3a60e333718c1c2a9c72112bc010])))
    (.tip ([0x1f3a60e463684c2f2acc71c129c010])))) (.fork (.fork (.fork (.tip
    ([0x1f3a60e4636bcc332a707271284010])) (.tip ([0x1f3a60e333670c462abc721129c010]))) (.fork (.tip
    ([0x1f3a60e1c3718c2f2a9c72112cc010])) (.tip ([0x1f3a60e333684c462a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x1f3a60e333670c462a9c72f1284010])) (.tip ([0x1f3a60e213670c332abc746129c010])))
    (.tip ([0x1f3a60e463684c272abc71c12cc010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1f3a60e2f369cc332b1871c1284010])) (.tip ([0x1f3a60e4636ccc2f2a70721129c010]))) (.fork (.tip
    ([0x1f3a60e2f3718c332a9c7211270010])) (.tip ([0x1f3a60e333718c1c2abc721129c010])))) (.fork
    (.fork (.tip ([0x1f3a60e333670c462a9c72f1284010])) (.tip ([0x1f3a60e2f3718c332a9c7211270010])))
    (.fork (.tip ([0x1f3a60e333670c272abc7211318010])) (.tip
    ([0x1f3a60e4636ccc212abc71c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x1f3a60e333718c2f2a707271284010])) (.tip ([0x1f3a60e333670c2f2b18721129c010]))) (.fork (.tip
    ([0x1f3a60e1c3718c2f2acc721129c010])) (.tip ([0x1f3a60e213718c332abc71c129c010])))) (.fork
    (.fork (.tip ([0x1f3a60e333670c462a9c72f1284010])) (.tip ([0x1f3a60e463670c332a8472f129c010])))
    (.tip ([0x1f3a60e3336bcc462a9c71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1f3a60e4636bcc332a9c71c1284010])) (.tip ([0x1f3a60e2f3718c332a8471c129c010]))) (.fork (.tip
    ([0x1f3a60e4636ccc1c2abc7271284010])) (.tip ([0x1f3a60e4636ccc1c2a9c72112bc010])))) (.fork
    (.fork (.tip ([0x1f3a60e273670c332abc7461284010])) (.tip ([0x1f3a60e1c3718c2f2a84733129c010])))
    (.tip ([0x1f3a60e463684c2f2a9c71c12cc010])))) (.fork (.fork (.fork (.tip
    ([0x1f3a60e1c3718c2f2a9c7331284010])) (.tip ([0x1f3a60e4636ccc2f2a70721129c010]))) (.fork (.tip
    ([0x1f3a60e2f3718c332a9c7211270010])) (.tip ([0x1f3a60e213718c332a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x1f3a60e46369cc332abc7211270010])) (.tip ([0x1f3a60e213670c332a9c74612bc010])))
    (.tip ([0x1f3a60e4636ccc272abc71c1284010]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x183a7ce273718c2f2acc7211270010])) (.tip
    ([0x183a7ce333718c272abc71c1284010]))) (.fork (.tip ([0x183a7ce273718c332abc71c1284010])) (.tip
    ([0x183a7ce1c3718c332abc721129c010])))) (.fork (.fork (.tip
    ([0x183a7ce333718c2f2a9c71c1284010])) (.tip ([0x183a7ce4636bcc332a70721129c010]))) (.fork (.tip
    ([0x183a7ce2f3670c332a9c7211318010])) (.tip ([0x183a7ce4636ccc2f2a8471c129c010]))))) (.fork
    (.fork (.fork (.tip ([0x183a7ce3336bcc462a9c71c1284010])) (.tip
    ([0x183a7ce2f3718c332a8471c129c010]))) (.fork (.tip ([0x183a7ce1c3718c332abc7271284010])) (.tip
    ([0x183a7ce213718c332abc71c129c010])))) (.fork (.fork (.tip
    ([0x183a7ce1c3718c2f2a9c7331284010])) (.tip ([0x183a7ce463670c2f2a84733129c010]))) (.tip
    ([0x183a7ce333684c2f2a9c71c1318010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x183a7ce333718c2f2a9c7211270010])) (.tip ([0x183a7ce2f3718c332a70721129c010]))) (.fork (.tip
    ([0x183a7ce4636bcc332a9c7211270010])) (.tip ([0x183a7ce463670c332abc721129c010])))) (.fork
    (.fork (.tip ([0x183a7ce333718c1c2a9c72f1284010])) (.tip ([0x183a7ce2f3670c332a9c7211318010])))
    (.fork (.tip ([0x183a7ce273718c332abc7211270010])) (.tip
    ([0x183a7ce4636ccc1c2abc721129c010]))))) (.fork (.fork (.fork (.tip
    ([0x183a7ce4636ccc2f2a707271284010])) (.tip ([0x183a7ce1c3718c332abc721129c010]))) (.fork (.tip
    ([0x183a7ce463670c2f2acc721129c010])) (.tip ([0x183a7ce213718c332a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x183a7ce2f3718c332a9c71c1284010])) (.tip ([0x183a7ce1c3718c212abc733129c010])))
    (.tip ([0x183a7ce333718c2f2a9c71c1284010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x183a7ce273718c2f2acc71c1284010])) (.tip ([0x183a7ce33369cc462abc71c1284010]))) (.fork (.tip
    ([0x183a7ce333718c2f2a9c71c1284010])) (.tip ([0x183a7ce463670c332abc721129c010])))) (.fork
    (.fork (.tip ([0x183a7ce2f3670c332a9c7461284010])) (.tip ([0x183a7ce463670c2f2a9c72112cc010])))
    (.fork (.tip ([0x183a7ce1c3718c272abc72112cc010])) (.tip
    ([0x183a7ce333684c462abc71c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x183a7ce463670c2f2acc7271284010])) (.tip ([0x183a7ce1c3718c2f2acc721129c010]))) (.fork (.tip
    ([0x183a7ce333718c1c2abc7271284010])) (.tip ([0x183a7ce4636ccc212abc71c129c010])))) (.fork
    (.fork (.tip ([0x183a7ce1c3718c332a9c72f1284010])) (.tip ([0x183a7ce463670c332a8472f129c010])))
    (.tip ([0x183a7ce2f3718c332a9c71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x183a7ce333718c2f2a9c71c1284010])) (.tip ([0x183a7ce333718c2f2a8471c129c010]))) (.fork (.tip
    ([0x183a7ce333718c1c2abc7271284010])) (.tip ([0x183a7ce333670c462a9c72112bc010])))) (.fork
    (.fork (.tip ([0x183a7ce333718c272abc71c1284010])) (.tip ([0x183a7ce333670c462a9c72112bc010])))
    (.tip ([0x183a7ce333684c2f2b1871c129c010])))) (.fork (.fork (.fork (.tip
    ([0x183a7ce3336bcc462a707271284010])) (.tip ([0x183a7ce2f3718c332a70721129c010]))) (.fork (.tip
    ([0x183a7ce333718c2f2a9c7211270010])) (.tip ([0x183a7ce4636ccc212a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x183a7ce273718c332abc7211270010])) (.tip ([0x183a7ce1c3718c212a9c73312bc010])))
    (.tip ([0x183a7ce333684c272abc71c1318010]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x183a7ce33369cc2f2b187211270010])) (.tip ([0x183a7ce273718c332abc71c1284010]))) (.fork (.tip
    ([0x183a7ce33369cc462abc71c1284010])) (.tip ([0x183a7ce333718c1c2abc721129c010])))) (.fork
    (.fork (.tip ([0x183a7ce333670c2f2a9c7461284010])) (.tip ([0x183a7ce463670c332abc721129c010])))
    (.fork (.tip ([0x183a7ce4636ccc2f2a9c7211270010])) (.tip
    ([0x183a7ce213718c332abc71c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x183a7ce4636ccc272abc71c1284010])) (.tip ([0x183a7ce4636bcc332a8471c129c010]))) (.fork (.tip
    ([0x183a7ce463670c332abc7271284010])) (.tip ([0x183a7ce333684c462abc71c129c010])))) (.fork
    (.fork (.tip ([0x183a7ce333718c2f2a9c71c1284010])) (.tip ([0x183a7ce1c3718c332a8472f129c010])))
    (.tip ([0x183a7ce333718c2f2a9c71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x183a7ce333718c272abc7211270010])) (.tip ([0x183a7ce4636bcc332a70721129c010]))) (.fork (.tip
    ([0x183a7ce1c3718c332abc7271284010])) (.tip ([0x183a7ce1c3718c332a9c72112bc010])))) (.fork
    (.fork (.tip ([0x183a7ce1c3718c272abc7331284010])) (.tip ([0x183a7ce463670c332a9c72112bc010])))
    (.tip ([0x183a7ce213718c2f2acc71c129c010])))) (.fork (.fork (.fork (.tip
    ([0x183a7ce333718c2f2a707271284010])) (.tip ([0x183a7ce463670c332abc721129c010]))) (.fork (.tip
    ([0x183a7ce2f3670c332b18721129c010])) (.tip ([0x183a7ce333718c212a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x183a7ce333718c1c2a9c72f1284010])) (.tip ([0x183a7ce333670c212abc746129c010])))
    (.tip ([0x183a7ce213718c272abc71c12cc010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x183a7ce33369cc2f2b1871c1284010])) (.tip ([0x183a7ce333718c2f2a70721129c010]))) (.fork (.tip
    ([0x183a7ce4636bcc332a9c71c1284010])) (.tip ([0x183a7ce1c3718c332abc721129c010])))) (.fork
    (.fork (.tip ([0x183a7ce463670c332a9c72f1284010])) (.tip ([0x183a7ce333670c2f2a9c7211318010])))
    (.fork (.tip ([0x183a7ce333718c272abc7211270010])) (.tip
    ([0x183a7ce463684c332abc71c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x183a7ce2f3670c332b187271284010])) (.tip ([0x183a7ce333718c2f2a70721129c010]))) (.fork (.tip
    ([0x183a7ce4636ccc1c2a9c72f1284010])) (.tip ([0x183a7ce463684c332abc71c129c010])))) (.fork
    (.fork (.tip ([0x183a7ce463670c332a9c72f1284010])) (.tip ([0x183a7ce2f3670c332a84746129c010])))
    (.tip ([0x183a7ce4636bcc332a9c71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x183a7ce2f3718c332a9c71c1284010])) (.tip ([0x183a7ce333718c2f2a8471c129c010]))) (.fork (.tip
    ([0x183a7ce463670c332abc7271284010])) (.tip ([0x183a7ce333718c1c2a9c72112bc010])))) (.fork
    (.fork (.tip ([0x183a7ce273718c332abc71c1284010])) (.tip ([0x183a7ce463670c332a9c72112bc010])))
    (.tip ([0x183a7ce213718c2f2a9c71c12cc010])))) (.fork (.fork (.fork (.tip
    ([0x183a7ce3336bcc462a707271284010])) (.tip ([0x183a7ce463670c332abc721129c010]))) (.fork (.tip
    ([0x183a7ce333670c2f2a9c7211318010])) (.tip ([0x183a7ce463684c332a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x183a7ce33369cc462abc7211270010])) (.tip ([0x183a7ce333670c212a9c74612bc010])))
    (.tip ([0x183a7ce333718c272abc71c1284010])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x183a7ce46369cc2f2acc7211270010])) (.tip ([0x183a7ce333718c272abc71c1284010])))
    (.fork (.tip ([0x183a7ce46369cc332abc71c1284010])) (.tip ([0x183a7ce463670c332abc721129c010]))))
    (.fork (.fork (.tip ([0x183a7ce463670c2f2a9c7331284010])) (.tip
    ([0x183a7ce1c3718c332abc721129c010]))) (.fork (.tip ([0x183a7ce333718c2f2a9c7211270010])) (.tip
    ([0x183a7ce4636bcc332a8471c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x183a7ce333718c272abc71c1284010])) (.tip ([0x183a7ce333718c2f2a8471c129c010]))) (.fork (.tip
    ([0x183a7ce333718c1c2abc7271284010])) (.tip ([0x183a7ce463684c332abc71c129c010])))) (.fork
    (.fork (.tip ([0x183a7ce463670c2f2a9c7331284010])) (.tip ([0x183a7ce333670c2f2a84746129c010])))
    (.tip ([0x183a7ce2f3684c332a9c71c1318010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x183a7ce4636ccc2f2a9c7211270010])) (.tip ([0x183a7ce333718c2f2a70721129c010]))) (.fork (.tip
    ([0x183a7ce3336bcc462a9c7211270010])) (.tip ([0x183a7ce333670c462abc721129c010])))) (.fork
    (.fork (.tip ([0x183a7ce463670c332a9c72f1284010])) (.tip ([0x183a7ce1c3718c332a9c72112bc010])))
    (.fork (.tip ([0x183a7ce273670c332abc7211318010])) (.tip
    ([0x183a7ce4636ccc1c2a8472f129c010]))))) (.fork (.fork (.fork (.tip
    ([0x183a7ce2f3718c332a707271284010])) (.tip ([0x183a7ce333718c1c2abc721129c010]))) (.fork (.tip
    ([0x183a7ce333670c2f2b18721129c010])) (.tip ([0x183a7ce463684c332a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x183a7ce2f3670c332a9c7461284010])) (.tip ([0x183a7ce463670c212abc733129c010])))
    (.tip ([0x183a7ce3336bcc462a9c71c1284010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x183a7ce46369cc2f2acc71c1284010])) (.tip ([0x183a7ce33369cc462abc71c1284010]))) (.fork (.tip
    ([0x183a7ce4636ccc2f2a9c71c1284010])) (.tip ([0x183a7ce4636ccc1c2abc721129c010])))) (.fork
    (.fork (.tip ([0x183a7ce1c3718c332a9c72f1284010])) (.tip ([0x183a7ce333718c2f2a9c7211270010])))
    (.fork (.tip ([0x183a7ce463670c272abc72112cc010])) (.tip
    ([0x183a7ce333718c212abc71c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x183a7ce333670c2f2b187271284010])) (.tip ([0x183a7ce463670c2f2acc721129c010]))) (.fork (.tip
    ([0x183a7ce333670c462abc7271284010])) (.tip ([0x183a7ce333718c212abc71c129c010])))) (.fork
    (.fork (.tip ([0x183a7ce333718c1c2a9c72f1284010])) (.tip ([0x183a7ce333670c462a8472f129c010])))
    (.tip ([0x183a7ce333718c2f2a9c71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x183a7ce4636ccc2f2a9c71c1284010])) (.tip ([0x183a7ce4636ccc2f2a8471c129c010]))) (.fork (.tip
    ([0x183a7ce333670c462abc7271284010])) (.tip ([0x183a7ce463670c332a9c72112bc010])))) (.fork
    (.fork (.tip ([0x183a7ce333670c272abc7461284010])) (.tip ([0x183a7ce1c3718c332a9c72112bc010])))
    (.tip ([0x183a7ce2f3684c332b1871c129c010])))) (.fork (.fork (.fork (.tip
    ([0x183a7ce333718c2f2a707271284010])) (.tip ([0x183a7ce2f3670c332b18721129c010]))) (.fork (.tip
    ([0x183a7ce463670c2f2a9c72112cc010])) (.tip ([0x183a7ce333718c212a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x183a7ce46369cc332abc7211270010])) (.tip ([0x183a7ce463670c212a9c73312bc010])))
    (.tip ([0x183a7ce273684c332abc71c1318010]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x183a7ce2f369cc332b187211270010])) (.tip ([0x183a7ce46369cc332abc71c1284010]))) (.fork (.tip
    ([0x183a7ce46369cc332abc71c1284010])) (.tip ([0x183a7ce333670c462abc721129c010])))) (.fork
    (.fork (.tip ([0x183a7ce2f3718c332a9c71c1284010])) (.tip ([0x183a7ce1c3718c2f2a9c72112cc010])))
    (.fork (.tip ([0x183a7ce4636bcc332a9c7211270010])) (.tip
    ([0x183a7ce463684c332abc71c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x183a7ce1c3718c2f2acc7271284010])) (.tip ([0x183a7ce3336bcc462a8471c129c010]))) (.fork (.tip
    ([0x183a7ce333670c462abc7271284010])) (.tip ([0x183a7ce333718c212abc71c129c010])))) (.fork
    (.fork (.tip ([0x183a7ce333670c2f2a9c7461284010])) (.tip ([0x183a7ce333718c1c2a8472f129c010])))
    (.tip ([0x183a7ce4636ccc2f2a9c71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x183a7ce4636ccc272abc7211270010])) (.tip ([0x183a7ce3336bcc462a70721129c010]))) (.fork (.tip
    ([0x183a7ce463670c332abc7271284010])) (.tip ([0x183a7ce463670c332a9c72112bc010])))) (.fork
    (.fork (.tip ([0x183a7ce463670c272abc7331284010])) (.tip ([0x183a7ce333718c1c2a9c72112bc010])))
    (.tip ([0x183a7ce463684c2f2acc71c129c010])))) (.fork (.fork (.fork (.tip
    ([0x183a7ce4636bcc332a707271284010])) (.tip ([0x183a7ce333670c462abc721129c010]))) (.fork (.tip
    ([0x183a7ce1c3718c2f2a9c72112cc010])) (.tip ([0x183a7ce333684c462a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x183a7ce333670c462a9c72f1284010])) (.tip ([0x183a7ce213670c332abc746129c010])))
    (.tip ([0x183a7ce463684c272abc71c12cc010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x183a7ce2f369cc332b1871c1284010])) (.tip ([0x183a7ce4636ccc2f2a70721129c010]))) (.fork (.tip
    ([0x183a7ce2f3718c332a9c7211270010])) (.tip ([0x183a7ce333718c1c2abc721129c010])))) (.fork
    (.fork (.tip ([0x183a7ce333670c462a9c72f1284010])) (.tip ([0x183a7ce2f3718c332a9c7211270010])))
    (.fork (.tip ([0x183a7ce333670c272abc7211318010])) (.tip
    ([0x183a7ce4636ccc212abc71c129c010]))))) (.fork (.fork (.fork (.tip
    ([0x183a7ce333718c2f2a707271284010])) (.tip ([0x183a7ce333670c2f2b18721129c010]))) (.fork (.tip
    ([0x183a7ce1c3718c2f2acc721129c010])) (.tip ([0x183a7ce213718c332abc71c129c010])))) (.fork
    (.fork (.tip ([0x183a7ce333670c462a9c72f1284010])) (.tip ([0x183a7ce463670c332a8472f129c010])))
    (.tip ([0x183a7ce3336bcc462a9c71c1284010]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x183a7ce4636bcc332a9c71c1284010])) (.tip ([0x183a7ce2f3718c332a8471c129c010]))) (.fork (.tip
    ([0x183a7ce4636ccc1c2abc7271284010])) (.tip ([0x183a7ce4636ccc1c2a9c72112bc010])))) (.fork
    (.fork (.tip ([0x183a7ce273670c332abc7461284010])) (.tip ([0x183a7ce1c3718c2f2a84733129c010])))
    (.tip ([0x183a7ce463684c2f2a9c71c12cc010])))) (.fork (.fork (.fork (.tip
    ([0x183a7ce1c3718c2f2a9c7331284010])) (.tip ([0x183a7ce4636ccc2f2a70721129c010]))) (.fork (.tip
    ([0x183a7ce2f3718c332a9c7211270010])) (.tip ([0x183a7ce213718c332a9c71c12bc010])))) (.fork
    (.fork (.tip ([0x183a7ce46369cc332abc7211270010])) (.tip ([0x183a7ce213670c332a9c74612bc010])))
    (.tip ([0x183a7ce4636ccc272abc71c1284010])))))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x1f3a9cdaf2acc721131800c])) (.tip ([0x1f3a84db32abc746129c00c]))) (.tip
    ([0x1f3abcdb32a9c746128400c]))) (.fork (.tip ([0x273accdc62abc721127c00c])) (.tip
    ([0x463abcdb32a7c721129c00c])))) (.fork (.fork (.tip ([0x333b18daf2a7c727128400c])) (.tip
    ([0x1f3accdaf2b18721129c00c]))) (.fork (.tip ([0x1f3b18daf2acc721129c00c])) (.tip
    ([0x333b18d9f2a9c72112bc00c]))))) (.fork (.fork (.fork (.tip ([0x1f3accdaf2a9c746128400c]))
    (.tip ([0x213accda72abc71f131800c]))) (.fork (.tip ([0x1f3b18db32abc727128400c])) (.tip
    ([0x463a7cda12a9c73312bc00c])))) (.fork (.fork (.tip ([0x1f3b18db32a9c72f128400c])) (.tip
    ([0x463abcdb32a8471f129c00c]))) (.fork (.tip ([0x463a84daf2acc71f129c00c])) (.tip
    ([0x1f3b18db32a9c72112bc00c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x273accdaf2b1871f128400c])) (.tip ([0x1f3b18db32abc721129c00c]))) (.tip
    ([0x463accdaf2a9c71f128400c]))) (.fork (.tip ([0x463accdaf2a9c71f128400c])) (.tip
    ([0x463a7cdb32a9c72112bc00c])))) (.fork (.fork (.tip ([0x463accdaf2a7c727128400c])) (.tip
    ([0x2f3b18db32a7c721129c00c]))) (.fork (.tip ([0x1f3b18daf2a9c72112cc00c])) (.tip
    ([0x1f3b18da12abc733129c00c]))))) (.fork (.fork (.fork (.tip ([0x463accda72abc71f128400c]))
    (.tip ([0x463accda72abc71f128400c]))) (.fork (.tip ([0x1f3accdc62abc727128400c])) (.tip
    ([0x1f3b18db32abc721129c00c])))) (.fork (.fork (.tip ([0x463accdaf2a9c71f128400c])) (.tip
    ([0x463a7cdaf2acc721129c00c]))) (.fork (.tip ([0x1f3accdaf2a9c721131800c])) (.tip
    ([0x463accda12a9c71f12bc00c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x273abcdb32b18721127c00c])) (.tip ([0x1f3accdc62abc721129c00c]))) (.tip
    ([0x1f3b18db32a9c72f128400c]))) (.fork (.tip ([0x273b18db32abc71f128400c])) (.tip
    ([0x463a7cdb32abc721129c00c])))) (.fork (.fork (.tip ([0x463accdaf2a7c727128400c])) (.tip
    ([0x1f3abcdb32b18721129c00c]))) (.fork (.tip ([0x463accdaf2a9c721127c00c])) (.tip
    ([0x213b18db32abc71f129c00c]))))) (.fork (.fork (.fork (.tip ([0x463abcdb32a9c71f128400c]))
    (.tip ([0x463accda72abc71f128400c]))) (.fork (.tip ([0x1f3b18db32abc727128400c])) (.tip
    ([0x1f3accdc62abc721129c00c])))) (.fork (.fork (.tip ([0x463a7cda72abc733128400c])) (.tip
    ([0x2f3b18db32a8471f129c00c]))) (.fork (.tip ([0x1f3a84daf2a9c74612cc00c])) (.tip
    ([0x1f3accdc62a9c72112bc00c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x333b18daf2a9c721127c00c])) (.tip ([0x333b18d9f2abc721129c00c]))) (.tip
    ([0x463a84da72abc71f12cc00c]))) (.fork (.tip ([0x1f3abcdb32a9c721131800c])) (.tip
    ([0x463a7cdaf2a84733129c00c])))) (.fork (.fork (.tip ([0x463accdaf2a9c71f128400c])) (.tip
    ([0x333b18daf2a8471f129c00c]))) (.fork (.tip ([0x463a7cda72abc72112cc00c])) (.tip
    ([0x213b18db32abc71f129c00c]))))) (.fork (.fork (.fork (.tip ([0x463a7cdaf2acc727128400c]))
    (.tip ([0x463a9cdb32abc71f128400c]))) (.fork (.tip ([0x1f3accdc62abc727128400c])) (.tip
    ([0x463a7cdb32a9c72112bc00c])))) (.fork (.fork (.tip ([0x463accd9f2a9c72f128400c])) (.tip
    ([0x1f3accdc62abc721129c00c]))) (.fork (.tip ([0x1f3accdaf2a9c746128400c])) (.tip
    ([0x1f3b18daf2a84733129c00c])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x273b18daf2acc721127c00c])) (.tip ([0x1f3b18db32abc721129c00c]))) (.tip
    ([0x1f3accdaf2a9c746128400c]))) (.fork (.tip ([0x1f3a9cdb32abc746128400c])) (.tip
    ([0x333b18daf2a7c721129c00c])))) (.fork (.fork (.tip ([0x463abcdb32a7c727128400c])) (.tip
    ([0x1f3b18daf2acc721129c00c]))) (.fork (.tip ([0x1f3b18daf2a9c72112cc00c])) (.tip
    ([0x463a84db32abc71f129c00c]))))) (.fork (.fork (.fork (.tip ([0x333b18daf2a9c71f128400c]))
    (.tip ([0x213a9cdb32abc71f131800c]))) (.fork (.tip ([0x1f3accdc62abc727128400c])) (.tip
    ([0x463a7cdb32abc721129c00c])))) (.fork (.fork (.tip ([0x1f3accdc62a9c72f128400c])) (.tip
    ([0x463accdaf2a8471f129c00c]))) (.fork (.tip ([0x213accdaf2b1871f129c00c])) (.tip
    ([0x1f3accda12a9c74612bc00c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1f3accdaf2a9c721131800c])) (.tip ([0x1f3b18da12abc733129c00c]))) (.tip
    ([0x2f3accdc62a9c71f128400c]))) (.fork (.tip ([0x333b18daf2a9c71f128400c])) (.tip
    ([0x463a7cdb32a9c72112bc00c])))) (.fork (.fork (.tip ([0x1f3b18daf2a9c733128400c])) (.tip
    ([0x1f3accdaf2a84746129c00c]))) (.fork (.tip ([0x2f3b18db32a9c721127c00c])) (.tip
    ([0x463accda12abc71f129c00c]))))) (.fork (.fork (.fork (.tip ([0x333b18da72abc71f128400c]))
    (.tip ([0x463accda72abc71f128400c]))) (.fork (.tip ([0x1f3b18db32abc727128400c])) (.tip
    ([0x463accd9f2abc721129c00c])))) (.fork (.fork (.tip ([0x463accd9f2a9c72f128400c])) (.tip
    ([0x463accdaf2a7c721129c00c]))) (.fork (.tip ([0x1f3abcdb32a9c721131800c])) (.tip
    ([0x213b18db32a9c71f12bc00c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x463a9cdaf2acc71f128400c])) (.tip ([0x1f3accda12abc746129c00c]))) (.tip
    ([0x2f3accdc62a9c71f128400c]))) (.fork (.tip ([0x273b18db32abc71f128400c])) (.tip
    ([0x463accdaf2a9c721127c00c])))) (.fork (.fork (.tip ([0x2f3accdc62a7c727128400c])) (.tip
    ([0x1f3accdaf2b18721129c00c]))) (.fork (.tip ([0x1f3accdaf2a9c721131800c])) (.tip
    ([0x1f3accda12abc746129c00c]))))) (.fork (.fork (.fork (.tip ([0x2f3accdc62a9c71f128400c]))
    (.tip ([0x333b18da72abc71f128400c]))) (.fork (.tip ([0x1f3b18db32abc727128400c])) (.tip
    ([0x1f3accdc62abc721129c00c])))) (.fork (.fork (.tip ([0x463a9cdb32abc71f128400c])) (.tip
    ([0x2f3accdc62a8471f129c00c]))) (.fork (.tip ([0x1f3b18daf2a9c72112cc00c])) (.tip
    ([0x1f3b18da12a9c73312bc00c])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x463accda72abc721127c00c])) (.tip ([0x213b18da72abc71f12cc00c]))) (.fork (.tip
    ([0x2f3b18db32a9c721127c00c])) (.tip ([0x463accd9f2a8472f129c00c])))) (.fork (.fork (.tip
    ([0x1f3b18db32a9c72f128400c])) (.tip ([0x463abcdb32a8471f129c00c]))) (.fork (.tip
    ([0x463a9cdb32abc721127c00c])) (.tip ([0x1f3a84db32a9c74612bc00c]))))) (.fork (.fork (.fork
    (.tip ([0x463accdaf2a7c727128400c])) (.tip ([0x273accdc62abc71f128400c]))) (.fork (.tip
    ([0x1f3accdc62abc727128400c])) (.tip ([0x1f3accdc62a9c72112bc00c])))) (.fork (.fork (.tip
    ([0x463a9cdb32abc721127c00c])) (.tip ([0x1f3b18db32abc721129c00c]))) (.fork (.tip
    ([0x1f3b18daf2a9c733128400c])) (.tip ([0x1f3b18db32a8472f129c00c]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x463a9cdaf2acc721127c00c])) (.tip
    ([0x463a84db32abc71f129c00c]))) (.tip ([0x463abcdb32a9c71f128400c]))) (.fork (.tip
    ([0x273b18db32abc721127c00c])) (.tip ([0x1f3b18daf2acc721129c00c])))) (.fork (.fork (.tip
    ([0x1f3abcdb32b18727128400c])) (.tip ([0x463accdaf2a7c721129c00c]))) (.fork (.tip
    ([0x463a7cdaf2acc721129c00c])) (.tip ([0x1f3a84db32abc746129c00c]))))) (.fork (.fork (.fork
    (.tip ([0x463accdaf2a9c71f128400c])) (.tip ([0x1f3a9cdb32abc721131800c]))) (.fork (.tip
    ([0x463a7cdb32abc727128400c])) (.tip ([0x1f3b18db32abc721129c00c])))) (.fork (.fork (.tip
    ([0x1f3accdc62a9c72f128400c])) (.tip ([0x1f3accdaf2a84746129c00c]))) (.fork (.tip
    ([0x213b18daf2acc71f129c00c])) (.tip ([0x213b18db32a9c71f12bc00c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x273abcdb32b1871f128400c])) (.tip ([0x213b18db32abc71f129c00c]))) (.tip
    ([0x1f3accdc62a9c72f128400c]))) (.fork (.tip ([0x1f3b18daf2a9c733128400c])) (.tip
    ([0x463accd9f2a9c72112bc00c])))) (.fork (.fork (.tip ([0x2f3accdc62a7c727128400c])) (.tip
    ([0x2f3accdc62a7c721129c00c]))) (.fork (.tip ([0x333b18daf2a9c721127c00c])) (.tip
    ([0x333b18da12abc71f129c00c]))))) (.fork (.fork (.fork (.tip ([0x1f3b18da72abc733128400c]))
    (.tip ([0x1f3accda72abc746128400c]))) (.fork (.tip ([0x463accd9f2abc727128400c])) (.tip
    ([0x463a7cdb32abc721129c00c])))) (.fork (.fork (.tip ([0x463a7cdb32a9c72f128400c])) (.tip
    ([0x1f3accdaf2b18721129c00c]))) (.fork (.tip ([0x213accdaf2a9c71f131800c])) (.tip
    ([0x1f3b18db32a9c72112bc00c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1f3a9cdaf2acc746128400c])) (.tip ([0x213accdc62abc71f129c00c]))) (.tip
    ([0x2f3b18db32a9c71f128400c]))) (.fork (.tip ([0x273accdc62abc71f128400c])) (.tip
    ([0x463a7cdaf2a9c72112cc00c])))) (.fork (.fork (.tip ([0x2f3b18db32a7c727128400c])) (.tip
    ([0x463abcdb32a7c721129c00c]))) (.fork (.tip ([0x463abcdb32a9c721127c00c])) (.tip
    ([0x213accdc62abc71f129c00c]))))) (.fork (.fork (.fork (.tip ([0x2f3b18db32a9c71f128400c]))
    (.tip ([0x1f3b18da72abc733128400c]))) (.fork (.tip ([0x333b18d9f2abc727128400c])) (.tip
    ([0x463accd9f2abc721129c00c])))) (.fork (.fork (.tip ([0x463accda72abc71f128400c])) (.tip
    ([0x1f3accdc62a8472f129c00c]))) (.fork (.tip ([0x463a84daf2a9c71f12cc00c])) (.tip
    ([0x213accdc62a9c71f12bc00c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1f3accda72abc721131800c])) (.tip ([0x333b18d9f2a8472f129c00c]))) (.tip
    ([0x1f3b18da72abc72112cc00c]))) (.fork (.tip ([0x463abcdb32a9c721127c00c])) (.tip
    ([0x463a7cdb32a8472f129c00c])))) (.fork (.fork (.tip ([0x463abcdb32a9c71f128400c])) (.tip
    ([0x463accdaf2a8471f129c00c]))) (.fork (.tip ([0x463accda72abc721127c00c])) (.tip
    ([0x463a84db32abc71f129c00c]))))) (.fork (.fork (.fork (.tip ([0x1f3accdaf2b18727128400c]))
    (.tip ([0x273b18db32abc71f128400c]))) (.fork (.tip ([0x463accd9f2abc727128400c])) (.tip
    ([0x1f3b18db32a9c72112bc00c])))) (.fork (.fork (.tip ([0x1f3a9cdb32abc721131800c])) (.tip
    ([0x463accd9f2abc721129c00c]))) (.fork (.tip ([0x463accdaf2a9c71f128400c])) (.tip
    ([0x333b18daf2a8471f129c00c])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x273accdaf2b18721127c00c])) (.tip ([0x213b18db32abc71f129c00c]))) (.tip
    ([0x463accdaf2a9c71f128400c]))) (.fork (.tip ([0x463a9cdb32abc71f128400c])) (.tip
    ([0x2f3b18db32a7c721129c00c])))) (.fork (.fork (.tip ([0x1f3accdaf2b18727128400c])) (.tip
    ([0x333b18daf2a7c721129c00c]))) (.fork (.tip ([0x463a7cdaf2a9c72112cc00c])) (.tip
    ([0x1f3b18db32abc721129c00c]))))) (.fork (.fork (.fork (.tip ([0x1f3abcdb32a9c746128400c]))
    (.tip ([0x1f3accda72abc746128400c]))) (.fork (.tip ([0x463accd9f2abc727128400c])) (.tip
    ([0x1f3b18db32abc721129c00c])))) (.fork (.fork (.tip ([0x463accd9f2a9c72f128400c])) (.tip
    ([0x1f3b18db32a8472f129c00c]))) (.fork (.tip ([0x213abcdb32b1871f129c00c])) (.tip
    ([0x463accda12a9c71f12bc00c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x463accdaf2a9c721127c00c])) (.tip ([0x333b18da12abc71f129c00c]))) (.tip
    ([0x1f3a84da72abc74612cc00c]))) (.fork (.tip ([0x2f3b18db32a9c71f128400c])) (.tip
    ([0x1f3b18daf2a84733129c00c])))) (.fork (.fork (.tip ([0x463a7cdaf2a9c733128400c])) (.tip
    ([0x463accdaf2a8471f129c00c]))) (.fork (.tip ([0x1f3b18da72abc72112cc00c])) (.tip
    ([0x1f3b18db32abc721129c00c]))))) (.fork (.fork (.fork (.tip ([0x1f3b18daf2acc727128400c]))
    (.tip ([0x1f3a9cdb32abc746128400c]))) (.fork (.tip ([0x1f3accdc62abc727128400c])) (.tip
    ([0x1f3b18db32a9c72112bc00c])))) (.fork (.fork (.tip ([0x463abcdb32a9c71f128400c])) (.tip
    ([0x463a7cdb32abc721129c00c]))) (.fork (.tip ([0x213abcdb32a9c71f131800c])) (.tip
    ([0x463a84db32a9c71f12bc00c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x273b18daf2acc71f128400c])) (.tip ([0x463accda12abc71f129c00c]))) (.tip
    ([0x1f3accdaf2a9c746128400c]))) (.fork (.tip ([0x1f3accdaf2a9c746128400c])) (.tip
    ([0x463abcdb32a9c721127c00c])))) (.fork (.fork (.tip ([0x1f3accdaf2b18727128400c])) (.tip
    ([0x463accdaf2a7c721129c00c]))) (.fork (.tip ([0x463accdaf2a9c721127c00c])) (.tip
    ([0x463accda12abc71f129c00c]))))) (.fork (.fork (.fork (.tip ([0x1f3accda72abc746128400c]))
    (.tip ([0x1f3accda72abc746128400c]))) (.fork (.tip ([0x463a7cdb32abc727128400c])) (.tip
    ([0x333b18d9f2abc721129c00c])))) (.fork (.fork (.tip ([0x463a7cdaf2a9c733128400c])) (.tip
    ([0x1f3b18daf2acc721129c00c]))) (.fork (.tip ([0x213b18daf2a9c71f12cc00c])) (.tip
    ([0x333b18da12a9c71f12bc00c])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x333b18da72abc721127c00c])) (.tip ([0x1f3accda72abc721131800c]))) (.fork (.tip
    ([0x2f3accdc62a9c721127c00c])) (.tip ([0x463a7cda12abc733129c00c])))) (.fork (.fork (.tip
    ([0x463a7cdb32a9c72f128400c])) (.tip ([0x1f3abcdb32a84746129c00c]))) (.fork (.tip
    ([0x1f3a84daf2acc746129c00c])) (.tip ([0x463a84db32a9c71f12bc00c]))))) (.fork (.fork (.fork
    (.tip ([0x1f3b18daf2acc727128400c])) (.tip ([0x273accdc62abc71f128400c]))) (.fork (.tip
    ([0x333b18d9f2a9c72f128400c])) (.tip ([0x463accd9f2a9c72112bc00c])))) (.fork (.fork (.tip
    ([0x273b18db32abc721127c00c])) (.tip ([0x1f3abcdb32b18721129c00c]))) (.fork (.tip
    ([0x333b18daf2a9c71f128400c])) (.tip ([0x2f3b18db32a8471f129c00c])))))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1f3accdc62a9c72f128400c])) (.tip ([0x1f3b18db32a9c72f128400c]))) (.tip
    ([0x1f3b18db32abc727128400c]))) (.fork (.tip ([0x1f3b18daf2acc727128400c])) (.tip
    ([0x1f3b18daf2a9c72112cc00c])))) (.fork (.fork (.tip ([0x1f3a9cdb32abc721131800c])) (.tip
    ([0x1f3b18db32abc721129c00c]))) (.fork (.tip ([0x1f3abcdb32a9c746128400c])) (.tip
    ([0x1f3b18db32a9c72f128400c]))))) (.fork (.fork (.fork (.tip ([0x1f3accdaf2b18721129c00c]))
    (.tip ([0x1f3b18db32abc721129c00c]))) (.fork (.tip ([0x1f3b18daf2a9c733128400c])) (.tip
    ([0x1f3accdaf2a9c746128400c])))) (.fork (.fork (.tip ([0x1f3accdc62abc721129c00c])) (.tip
    ([0x1f3abcdb32a9c746128400c]))) (.fork (.tip ([0x1f3b18daf2a9c72112cc00c])) (.tip
    ([0x1f3accdc62abc727128400c])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1f3b18db32a8472f129c00c])) (.tip ([0x1f3accda72abc721131800c]))) (.fork (.tip
    ([0x1f3b18da72abc72112cc00c])) (.tip ([0x1f3b18da12abc733129c00c])))) (.fork (.fork (.tip
    ([0x1f3b18da12a9c73312bc00c])) (.tip ([0x1f3accda12abc746129c00c]))) (.fork (.tip
    ([0x1f3b18daf2acc721129c00c])) (.tip ([0x1f3b18db32abc721129c00c]))))) (.fork (.fork (.fork
    (.tip ([0x1f3b18daf2a9c72112cc00c])) (.tip ([0x1f3accdaf2b18721129c00c]))) (.fork (.tip
    ([0x1f3a9cdb32abc746128400c])) (.tip ([0x1f3b18db32a9c72112bc00c])))) (.fork (.fork (.tip
    ([0x1f3abcdb32a9c721131800c])) (.tip ([0x1f3abcdb32a9c721131800c]))) (.fork (.tip
    ([0x1f3accdc62abc721129c00c])) (.tip ([0x1f3accdc62a9c72112bc00c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x1f3b18daf2acc721129c00c])) (.tip ([0x1f3accdc62abc721129c00c])))
    (.tip ([0x1f3abcdb32b18721129c00c]))) (.fork (.tip ([0x1f3a9cdb32abc721131800c])) (.tip
    ([0x1f3accdc62a9c72112bc00c])))) (.fork (.fork (.tip ([0x1f3abcdb32a9c746128400c])) (.tip
    ([0x1f3b18db32a9c72112bc00c]))) (.fork (.tip ([0x1f3b18db32a9c72112bc00c])) (.tip
    ([0x1f3b18db32a8472f129c00c]))))) (.fork (.fork (.fork (.tip ([0x1f3b18da12a9c73312bc00c]))
    (.tip ([0x1f3b18da72abc733128400c]))) (.fork (.tip ([0x1f3accdc62abc727128400c])) (.tip
    ([0x1f3b18db32abc721129c00c])))) (.fork (.fork (.tip ([0x1f3abcdb32a9c721131800c])) (.tip
    ([0x1f3b18db32a9c72f128400c]))) (.fork (.tip ([0x1f3accdc62a9c72112bc00c])) (.tip
    ([0x1f3b18db32abc721129c00c])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1f3a84db32a9c74612bc00c])) (.tip ([0x1f3b18daf2a84733129c00c]))) (.fork (.tip
    ([0x1f3b18db32abc727128400c])) (.tip ([0x1f3b18db32abc721129c00c])))) (.fork (.fork (.tip
    ([0x1f3accdaf2b18727128400c])) (.tip ([0x1f3b18db32abc721129c00c]))) (.fork (.tip
    ([0x1f3accdaf2a84746129c00c])) (.tip ([0x1f3b18db32a9c72112bc00c]))))) (.fork (.fork (.fork
    (.tip ([0x1f3b18db32abc721129c00c])) (.tip ([0x1f3accdaf2a9c721131800c]))) (.fork (.tip
    ([0x1f3b18daf2a9c733128400c])) (.tip ([0x1f3b18db32a9c72f128400c])))) (.fork (.fork (.tip
    ([0x1f3abcdb32a84746129c00c])) (.tip ([0x1f3b18daf2acc721129c00c]))) (.fork (.tip
    ([0x1f3accdaf2a9c746128400c])) (.tip ([0x1f3b18db32a9c72f128400c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1f3a84db32a9c74612bc00c])) (.tip
    ([0x1f3b18db32abc721129c00c]))) (.tip ([0x1f3accdc62abc727128400c]))) (.fork (.tip
    ([0x1f3accdc62abc727128400c])) (.tip ([0x1f3accdaf2a9c721131800c])))) (.fork (.fork (.tip
    ([0x1f3b18db32a8472f129c00c])) (.tip ([0x1f3abcdb32a9c721131800c]))) (.fork (.tip
    ([0x1f3accdc62abc727128400c])) (.tip ([0x1f3b18db32a9c72112bc00c]))))) (.fork (.fork (.fork
    (.tip ([0x1f3b18daf2acc727128400c])) (.tip ([0x1f3abcdb32a9c746128400c]))) (.fork (.tip
    ([0x1f3abcdb32b18727128400c])) (.tip ([0x1f3b18db32abc727128400c])))) (.fork (.fork (.tip
    ([0x1f3b18daf2acc721129c00c])) (.tip ([0x1f3b18daf2a9c733128400c]))) (.fork (.tip
    ([0x1f3accdaf2a9c721131800c])) (.tip ([0x1f3b18db32abc721129c00c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x1f3accdc62a9c72f128400c])) (.tip ([0x1f3abcdb32b18721129c00c]))) (.fork (.tip
    ([0x1f3accdaf2a9c746128400c])) (.tip ([0x1f3b18db32a9c72112bc00c])))) (.fork (.fork (.tip
    ([0x1f3accda12a9c74612bc00c])) (.tip ([0x1f3accdc62abc721129c00c]))) (.fork (.tip
    ([0x1f3accdaf2b18721129c00c])) (.tip ([0x1f3b18db32abc721129c00c]))))) (.fork (.fork (.fork
    (.tip ([0x1f3accdc62a9c72f128400c])) (.tip ([0x1f3b18daf2a9c72112cc00c]))) (.fork (.tip
    ([0x1f3a9cdb32abc746128400c])) (.tip ([0x1f3accda12abc746129c00c])))) (.fork (.fork (.tip
    ([0x1f3b18db32a9c72112bc00c])) (.tip ([0x1f3b18da72abc72112cc00c]))) (.fork (.tip
    ([0x1f3accdaf2b18727128400c])) (.tip ([0x1f3accdc62abc721129c00c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x1f3a84db32abc746129c00c])) (.tip ([0x1f3accdc62a9c72f128400c])))
    (.tip ([0x1f3b18db32a9c72112bc00c]))) (.fork (.tip ([0x1f3a84db32abc746129c00c])) (.tip
    ([0x1f3accdc62a8472f129c00c])))) (.fork (.fork (.tip ([0x1f3accdaf2a9c721131800c])) (.tip
    ([0x1f3b18da12abc733129c00c]))) (.fork (.tip ([0x1f3accdc62a9c72112bc00c])) (.tip
    ([0x1f3accdc62a9c72f128400c]))))) (.fork (.fork (.fork (.tip ([0x1f3accda12a9c74612bc00c]))
    (.tip ([0x1f3accda72abc746128400c]))) (.fork (.tip ([0x1f3accdaf2a9c746128400c])) (.tip
    ([0x1f3accdc62a8472f129c00c])))) (.fork (.fork (.tip ([0x1f3accda72abc721131800c])) (.tip
    ([0x1f3b18db32abc727128400c]))) (.fork (.tip ([0x1f3b18db32a8472f129c00c])) (.tip
    ([0x1f3accdc62abc721129c00c])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1f3accdc62abc727128400c])) (.tip ([0x1f3accdaf2a84746129c00c]))) (.fork (.tip
    ([0x1f3b18daf2a84733129c00c])) (.tip ([0x1f3b18daf2a9c733128400c])))) (.fork (.fork (.tip
    ([0x1f3accdc62a9c72f128400c])) (.tip ([0x1f3b18db32abc727128400c]))) (.fork (.tip
    ([0x1f3abcdb32a84746129c00c])) (.tip ([0x1f3accda72abc746128400c]))))) (.fork (.fork (.fork
    (.tip ([0x1f3abcdb32b18721129c00c])) (.tip ([0x1f3abcdb32b18721129c00c]))) (.fork (.tip
    ([0x1f3b18db32a9c72f128400c])) (.tip ([0x1f3b18da72abc733128400c])))) (.fork (.fork (.tip
    ([0x1f3abcdb32b18727128400c])) (.tip ([0x1f3accdaf2b18721129c00c]))) (.fork (.tip
    ([0x1f3b18db32abc721129c00c])) (.tip ([0x1f3b18db32abc727128400c]))))))))) i)

/-- The stage with 15 crossings scanned. -/
noncomputable def stage15 : Stage :=
  readStage 15 270 1 [24, 28, 23, 26, 17, 25, 20, 22, 19, 3, 18, 5, 16, 12, 15,
  10, 13, 6, 11, 4, 8, 1, 2, 7] [(1, 7), (2, 6), (7, 5), (4, 8), (8, 0), (6, 10), (11, 3), (10, 12),
  (13, 5), (12, 14), (15, 3), (5, 17), (16, 14), (3, 19), (18, 14), (19, 21), (20, 22), (22, 14),
  (17, 25), (25, 23), (23, 27), (26, 14), (24, 28), (28, 0)] (.fork (.fork (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [] 0 128
  [0x20813600101018004102547020201e808204d8e040400a010408900080800a020813a001010004005])) (.tip
  (readGen [0x54709366c006] 5 133
  [0x3f026ca8202083007e04d89040410200fc09d12080820201f813600101026c004]))) (.tip (readGen
  [0x54d9b1c24006] 5 133
  [0x1f813638101026c03f026c48202042007e04d95040408200fc09d12080810202081120010101e8005]))) (.fork
  (.tip (readGen [0x151c38d9b3a74008] 4 132
  [0x20813a0010103580410274a8202036808204e8e040404f00fc08900080808a01f8136541010104005])) (.tip
  (readGen [0x1d1c38a95366c008] 6 134
  [0x23800202063807e04d8e04040c4010409d360808186020811c2410102b803f026ca82120010200a0005, 0x3f]))))
  (.fork (.fork (.tip (readGen [0x7471b1224006] 5 133
  [0x8401f811c2410101fc04102547020202a807e04709040404a00fc09d2a080804a01f813a6c1010090006,
  0xfc0890008081])) (.tip (readGen [0xe366c004] 2 130
  [0x480208136381010288041027470202050807e04700040406600fc08900080803a01f813a00101000c009,
  0x1f812a38101035003f026c7020205b80820470904040aa010409b2a08081]))) (.fork (.tip (readGen
  [0x6c002] 1 129
  [0x4001f81362410101bc03f023800202031007e04e9b040406100fc08900080803601f813a001010008007,
  0x7e04a8e04040d100fc09b1c08081])) (.tip (readGen [0x1b1c38e9d2a54008] 6 134
  [0x1f811c00101043003f0274a820207c808204a8904040f700fc09d36080819201f811200101017c005]))))) (.fork
  (.fork (.fork (.tip (readGen [0x1b1c24004] 2 130
  [0xe802081362410100a803f02384820200e808204a8e0404017010409b2a0808026020813a241010044007,
  0x820470004040aa00fc09b0008080])) (.tip (readGen [0x6ca951c74486] 7 135
  [0x8204a80040410500fc09d0008081300208136541010248003]))) (.fork (.tip (readGen
  [0x5471b1224006] 3 131
  [0xa401f813a6c1010144041027448202022007e04709040402e010409b1c0808042020812a241010064007,
  0x7e0448004040e300fc09b2a08080])) (.tip (readGen [0x74d9b1c384892a5400a] 7 135
  [0x10409b1208081f0020812a241010328002])))) (.fork (.fork (.tip (readGen [0x1b1c38a951224008]
  6 134 [0x274a820202f807e04d9504384820402e008204709040405a00fc09d12080809601f81365410100c4008,
  0x4102380020207f008204a9b120c0810e01f813a241010214041])) (.tip (readGen
  [0x744891c38a95366c00a] 5 133
  [0x9a020811c2410103000410274d820205a008204d9504040b200fc08e000808102020813a3810101cc007,
  0x8204d8e040410100fc09b1208081]))) (.fork (.tip (readGen [0x74489366c006] 3 131
  [0x1f812a381010388041026c4820205c007e04d8e04040ab010408e0008080ea020813a6c10101c4005])) (.tip
  (readGen [0x6c70e2a54006] 5 133
  [0xec02081365410103d003f027448202078808204e9b04040c800fc08900080810802081360010101e8007,
  0x8204700040410201040951208081])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [0xe366ce9d1224008] 4 132
  [0x20813a0010101c8041025470202022808204e8e040402c00fc09d12080804601f8136541010024005])) (.tip
  (readGen [0x151c6c004] 8 136 [0x20813a24101042403f026ca8212001020178002]))) (.tip
  (readGen [0x6c71d1224006] 8 137 [0x7e04a8e040409a010409d2a080811401f812a2410100f0003])))
  (.fork (.tip (readGen [0x6c71d1224006] 5 133
  [0x64020813a6c1010128041026c4820201b807e04a890404033010408e120808048020813a541010058007,
  0x8204a8004040f300fc08e0008081])) (.tip (readGen [0x1d366c70e2a54008] 6 134
  [0x3f025448202068007e04d9504040c9010409b00080818e02081120010100e4004])))) (.fork (.fork (.tip
  (readGen [0x1d1c38d9b1224008] 7 136
  [0x7e04709040408801040951c08080ba01f813a5410100a4003])) (.tip (readGen [0x54e9d1c6c006] 5
  133 [0x8001f813a3810102f804102384820205a008204d9504040a900fc08e0008080d401f8112001010094009,
  0x1f813a38101040803f027470202075807e04e9504040c200fc09d3608081]))) (.fork (.tip (readGen
  [0x1b1c38004] 4 132
  [0xe001f812a00101037403f0274d820206280820470004040c1010409d0008080d20208112001010124006,
  0xfc0950008081])) (.tip (readGen [0x5470e126c006] 5 133
  [0xec020812a2410103ac03f027448202074807e04e9b04040cf00fc09512080817c01f812a001010254009,
  0x208136241010418041025448202081008204a8e04040fc00fc08e0008081]))))) (.fork (.fork (.fork (.tip
  (readGen [0x1b2a5471d1224008] 4 132
  [0x18020812a24101014c03f025470202024008204e950404045010409b12080806801f813a6c1010068007,
  0x7e04a8004040e700fc09b0008081])) (.tip (readGen [0x1b2a5471d1224008] 8 136
  [0x1f813a541010278e817e6c0c12a05f8002fc2000268002]))) (.fork (.tip (readGen
  [0x151c38d9b1224008] 6 134
  [0x360609502f87017c240be0005f850002e008204e95040405900fc08e120808062020813a381010098006,
  0x20812a24101025c0420238a890604087])) (.tip (readGen [0x151c6c004] 4 132
  [0xb2020813a54101035c03f025470202060807e04480040405600fc0890008080a8020813a00101010400a,
  0x10409b120808200020811c0010103c004102544820207400820470004040dd010409d3608081])))) (.fork (.fork
  (.tip (readGen [0x6c71d1224006] 7 135
  [0x8204a8004040f800fc09b2a080807601f812a2410100e8003])) (.tip (readGen [0x1d366c004] 4 132
  [0x1f811c24101033003f023800202062807e04e9b04040c100fc0951c080817601f81363810102e8005]))) (.fork
  (.tip (readGen [0x6c702] 5 133
  [0xe801f813a00101031803f025470202047807e04480040408200fc09b2a08080f401f813a2410101e4006,
  0xfc0950008081])) (.tip (readGen [0x1b1c744892a54008] 8 136
  [0x7e04d9504040fb01040892a0018100f0002]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0xe2a54d9b3a74008] 4 132
  [0x4102740020205f808204e8e0404065010409b1c08080820208112001010024004])) (.tip (readGen
  [0x5470e366c006] 7 135
  [0x8204d95040410800fc09d12080820a01f012a240030204c808204709000c08112020811200101016c005, 0x0])))
  (.tip (readGen [0x1b1c38a951224008] 6 134
  [0x27448202042808404d9504384820402e007e04709040405a010409d36080807202081365410100c4007,
  0x7e0448004040f900f80953624181021c041]))) (.fork (.tip (readGen [0x151c6ce9d1224008] 4 132
  [0xc801f813a241010150041026ca8202022807e04e95040401a00fc09d1c080802a01f8136381010024006,
  0x10409d0008081])) (.tip (readGen [0x5471d366c006] 7 135
  [0x7e04e9b0404108010409b1208081da020811c00101032803f026ca8212001020174004])))) (.fork (.fork (.tip
  (readGen [0x1d1c38d9b1224008] 6 134
  [0x7e04709040408301040951c08080b2740c13605f950304001821000050020813a541010098004])) (.tip
  (readGen [0x38a95366c006] 3 131
  [0xa6020811c2410102bc03f026ca8202053007e04e8e04040a500fc089000808042020813a001010010008,
  0x3f026c70202071807e04d8e04040d8010409b1c08081]))) (.fork (.tip (readGen [0x1b1c74004] 4 132
  [0x4e01f813a0010101e0041025470202036808204d950404065010409d2a080809e02081120010100b0007,
  0x820470004040ba00fc08e0008081])) (.tip (readGen [0x5471d126c006] 5 133
  [0xd201f813654101039403f02744820205f008204e8e04040b400fc09500080811c02081363810101cc007,
  0x7e0470004040f100fc09d2a08081]))))) (.fork (.fork (.fork (.tip (readGen
  [0x15366c71d1224008] 4 132
  [0x600208136541010120041026c48202017807e04709040402200fc09d36080802a01f813a381010024007,
  0x7e04d8004040ef010408e0008081])) (.tip (readGen [0x1b2a5471d1224008] 6 134
  [0x3f025400202083807e04d95040409c00fc09d36080812c01f813a001010240004]))) (.fork (.tip
  (readGen [0x5471b1224006] 5 133
  [0x10409b2a08080b001f813a54101015403f023848202018008204a9b1c0c0804e020813a381010094007,
  0x3f02240020205f007e04a890404095])) (.tip (readGen [0x5470e366c006] 3 131
  [0xbc01f813654101036003f0274a820206a807e04a8e04040a600fc0890008080a401f813a001010100007,
  0x8204a8904040e6010408e0008081])))) (.fork (.fork (.tip (readGen [0x74d9b2a5470e122400a] 5
  133 [0x9e020813a6c1010254041026c4820204a007e04a89040405701040951c080806e02081362410100d4006,
  0x1040950008081])) (.tip (readGen [0xe2a54e9d126c008] 6 134
  [0xfa020813a3810103b003f023848202061807e04d9504040b6010409d36080815c01f811c001010214008,
  0x41027470202081807e04e8904040fe010409d2a08081]))) (.fork (.tip (readGen [0x24d9b1c38006] 3
  131 [0x1f812a0010103b803f025470202045807e04d80040407c00fc09b1208080ec01f813a2410101d4005]))
  (.tip (readGen [0x1b1c54004] 6 134
  [0x10409b2a08081f2020813a2410103d40410274a8202064808404709000c080b802081120010100c4006,
  0x7e047000404104])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x6c70e3a74006] 3
  131 [0xec020813a0010101a00410274d8202032008204e95040404e00fc08900080802401f812a38101003c007,
  0x820470004040a300fc09d0008080])) (.tip (readGen [0x74a951c6c006] 7 135
  [0x8204709040410d010409512080821601f813a54101042003f0274d8212001020174004]))) (.tip (readGen
  [0x74489366ca951c3800a] 5 133 [0x7e04a800404101010409b000808128020813a6c1010238003]))) (.fork
  (.tip (readGen [0x15366c704] 2 130
  [0x20813600101036c03f023800202052007e04d950404066010409d00080809a020811200101004c005])) (.tip
  (readGen [0x3849d366c006] 5 133
  [0xf8020812a38101033c041025448202066807e04d8904040b2010409b12080815a020811c0010100dc006,
  0xfc09d3608081])))) (.fork (.fork (.tip (readGen [0x6c71d1224006] 5 133
  [0xfc0951c080806a01f81365410100b403f0274709060402700fc08e12080804801f813a541010058008,
  0x20811c0010102b403f027448202041007e04e800404079])) (.tip (readGen [0x38e9d126c006] 5 133
  [0xf8020812a3810103a403f023848202061007e04e9504040b400fc09d36080815a01f811c0010101fc006,
  0x10409d1208081]))) (.fork (.tip (readGen [0x1d366ca951c38008] 4 132
  [0xb2020812a38101031403f0274d8202046807e04d89040408c00fc09b0008080da02081120010100d0006,
  0xfc0950008081])) (.tip (readGen [0x5471d126c006] 7 135
  [0x4102747020207f807e0470004040fa00fc09d3608081da01f8136001010248004]))))) (.fork (.fork (.fork
  (.tip (readGen [0x74d9b1224006] 3 131
  [0x1f81120010102e0041025470202028807e04709040402b010409d36080803e0208136381010078005])) (.tip
  (readGen [0x5471d1224006] 7 135 [0x8204e9b040409d00fc09b2a080813001f813a001010248003])))
  (.fork (.tip (readGen [0x151c38d9b1224008] 7 136
  [0x3f02544820204c808204709040408900fc09d2a08080ba020813a3810100a4004])) (.tip (readGen
  [0x1d366c70e2a54008] 4 132
  [0xba01f811c001010364041025400202062807e0470004040bb010409b0008080ca01f81120010100bc008,
  0x41026c48202077807e04d9504040df00fc09d3608081])))) (.fork (.fork (.tip (readGen
  [0x1b1c74a951224008] 9 138 [])) (.tip (readGen [0x5470e366c006] 5 133
  [0x26ca820205f007e04e9504040bd010408e12080816a020812a00101023c04102547021200102009c009,
  0x4102544820208300820470004040f4010409b2a08081d6020813a24101039403f]))) (.fork (.tip
  (readGen [0x1b1c24004] 4 132
  [0xe401f812a38101024c041026ca8202040008204d89040407e010409d1208080fa02081120010101e0006,
  0xfc0950008081])) (.tip (readGen [0xe126c004] 6 134
  [0x8204a8e040410a00fc0951208081fc020813a2410103f403f026c4821c00102021c004])))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x1b3a74004] 2 130
  [0x20813a00101028804102547020201f808204e8e040400c010408900080800e020813638101000c005])) (.tip
  (readGen [0x151c6c004] 6 134
  [0x1f812a241010428041026ca8202082008204e890404103010409b00080812201f8112001010168005]))) (.tip
  (readGen [0x1b1c24004] 6 134
  [0x25cd8182540c1120608002fc200021c041027448202041807c04a8e120c080b801f812a2410100c4005,
  0x20812a38101]))) (.fork (.tip (readGen [0x151c24004] 2 130
  [0x20813600101038403f026c48202028008204e89040404300fc09b2a080802e01f813638101004c005])) (.tip
  (readGen [0x1d1c6c004] 6 134
  [0x7e04a8e040410c010408e1208081fa020813a54101030c03f0274d82120010200a0004])))) (.fork (.fork (.tip
  (readGen [0x7470e2a54d9b122400a] 5 133
  [0x26c7020202b808204709040402d00fc09b2a08e8e0408027010409d36080804a0208136541010090007,
  0x10408900080818001f811c241010204041])) (.tip (readGen [0x6c002] 3 131
  [0x4c01f813a38101028c04102380020203b007e04e89040407100fc08e0008080d001f811200101007c008,
  0x3f025470202069807e04d8e04040b9010409b1c08081]))) (.fork (.tip (readGen [0x1b1c38004] 2 130
  [0xe8020812a3810101ac041026c00202033008204e9b0404063010408900080805401f813a001010030009,
  0x1f812a00101036c04102380020205b807e0470004040a200fc09b1208080])) (.tip (readGen
  [0x151c74489366c008] 4 132
  [0xde01f813654101039c03f0274d8202072007e04d8904040bb010409b1c080816001f812a001010230006,
  0xfc08e0008081]))))) (.fork (.fork (.fork (.tip (readGen [0x1b1c38e9d1224008] 4 132
  [0xee020813a2410101240410274d8202016007e04709040402001040951c0808034020813a541010054008,
  0x41023800202056008204e89040407e00fc09d0008080])) (.tip (readGen [0x151c74484] 8 136
  [0x1f8136001010424041026ca823a001020268002]))) (.fork (.tip (readGen [0x151c38d9b1224008] 4
  132 [0xac02081365410101500410274a8202029808204e89040404500fc08e120808064020812a38101008c008,
  0x3f02240020205e007e04a890404093010409b2a08080])) (.tip (readGen [0x5471d366c006] 3 131
  [0xb802081365410103540410274d8202069807e04d8e04040a500fc0950008080d801f8112001010144007,
  0x8204d8904040e2010408e0008081])))) (.fork (.fork (.tip (readGen [0x6c7151224006] 5 133
  [0x10408e1208080b001f813a5410100cc03f026ca8202018008204a8e120c0804e020813a241010058009,
  0xfc0890008081e801f811c0010102d403f026ca8202042007e04a890404082])) (.tip (readGen
  [0x1d122470e366c008] 6 134
  [0xfc09d3608081fa01f812a2410103380410274a820205b007e04700040408301040891c0018100a0006,
  0x8204a8e0404107]))) (.fork (.tip (readGen [0x7448e366c006] 5 133
  [0xfc0951c08081ca01f813a3810102b404102380020203c808204d95040407301040893a00181009c005])) (.tip
  (readGen [0x6c7092a54006] 5 133
  [0x20811c00101041803f026c4820207b007e04a8904040f400fc09d1208081e601f812a001010208005])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0x6c702] 1 129
  [0x400208136001010188041026ca8202026007e04480040401000fc0951c080801a01f813a00101002c006,
  0x10408e0008081])) (.tip (readGen [0x5470e126c006] 7 135
  [0xfc09d120808216020812a24101042003f026c4822a001020264003]))) (.tip (readGen
  [0x1b1c54e9d1224008] 9 138 [0x1f813a38101027c001]))) (.fork (.tip (readGen
  [0x1b1c38e9d1224008] 6 134
  [0x2540020207b807e04a89040405f010409d2a0808096020813a6c10100e00410274d821c2410200a0006,
  0x1f811c0010103f4041])) (.tip (readGen [0x1d366c70e2a54008] 8 136
  [0x2081362410103ec03f026ca82120010200f0002])))) (.fork (.fork (.tip (readGen
  [0x6c70e1224006] 3 131
  [0x8e01f812a2410100b803f0274d8202015807e04709040401f01040951c080803201f813a241010048009,
  0x20811c00101032c03f026c4820203e007e04480040407600fc09b1208080])) (.tip (readGen
  [0x2470e366c006] 3 131
  [0xcc01f813624101032c03f02384820205c807e04d9504040af00fc09d12080815601f811c0010101f0006,
  0x1040951c08081]))) (.fork (.tip (readGen [0x1b1c38a953a74008] 6 134
  [0x4102740020207c808204e9b04040c7010408e000808186020811200101012c004])) (.tip (readGen
  [0x744892a5470e366c00a] 7 135
  [0x1c0010103e0041026ca8202076807e04e8904540020404c808204a80040409800fc0892a001810174006,
  0xfc09d2a080820a01f81]))))) (.fork (.fork (.fork (.tip (readGen [0x6ca951c38e9d122400a] 5
  133 [0x2a01f813a00101023804102544820202a807e04a8e040404a010409d2a080808c020813a6c10100d4007,
  0x7e04a8004040e9010409d1208081])) (.tip (readGen [0x1b2a5471d1224008] 9 138
  [0x1f813a54101027c001]))) (.fork (.tip (readGen [0x5471b1224006] 7 135
  [0x7e04480040410800fc09d12080813a02081365410e120810112020813654101016c004])) (.tip (readGen
  [0x1d2a5470e366c008] 6 134
  [0x25448202075007e0470004040c900fc09b2a0808188020813a541090008100b801f8112001010164006,
  0x1f813a541010410041])))) (.fork (.fork (.tip (readGen [0x1b1c74a951224008] 8 136
  [0x3605f80030410000f0001])) (.tip (readGen [0x7470e366c006] 5 133
  [0x26ca8202060007e04a8e04040bd010408e12080816401f811c2410102b404102747021200102009c007,
  0xfc08e00080818c020813a6c101030803f]))) (.fork (.tip (readGen [0x15366c704] 6 134
  [0x26c0020207c807e04e8004040c700fc09b1c080812201f81365410900081010e020813a2410101ec005, 0x3f]))
  (.tip (readGen [0x1d126c70e2a54008] 8 136
  [0x10408e000808212020813a6c10103ec03f026ca823a001020228003]))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readGen [0x1d1224004] 2 130
  [0x2081360010101c0041025470202021808204d89040401c010409b1c080802201f813a6c101001c005])) (.tip
  (readGen [0x92a5470e366c008] 6 134
  [0x41026c48202085008204e89040410700fc095120808208020812a00101025c004]))) (.tip (readGen
  [0x1b1c54e9d1224008] 8 136
  [0x7e04e8e040409e3a05f9b0304a817e000bf080008a01040953a2418100f0003]))) (.fork (.tip (readGen
  [0x151c6ce9d1224008] 6 134
  [0x8204e8004040ec00fc09b2a08e89040805c010409d1c080809601f813a6c10100d8004])) (.tip (readGen
  [0x1b1c74004] 6 134 [0x7e04a8004040c9010409b2a080818e01f81120010100e0003])))) (.fork (.fork
  (.tip (readGen [0x54e9d1c38d9b122400a] 7 135
  [0xfc08e12080810c020813a38101016cd817e540c11c05f80030420000a4003])) (.tip (readGen
  [0xe366c004] 4 132
  [0xac020813638101030403f02547020205e00820470904040b1010409d1c080814e01f811200101008c006,
  0x1040951c08081]))) (.fork (.tip (readGen [0x6c702] 3 131
  [0x1f812a001010378041023800202053007e04d80040406800fc09d0008080ce020811200101011c005])) (.tip
  (readGen [0x92a5470e366c008] 4 132
  [0xe402081362410103a0041027448202073807e04a8904040bc01040951c080816201f812a00101024c007,
  0x8204d95040410000fc08e0008081]))))) (.fork (.fork (.fork (.tip (readGen
  [0x1b1c54e9d1224008] 6 134
  [0x26ca8202025807e04e950404038010409d12080806201f013a5410e12081005001f811c241010098007,
  0x10409d0008081ea020811c0010102d803f])) (.tip (readGen [0x6ca951c38e9d122400a] 7 135
  [0x7e04a80040410b00fc09d2a080813a020813a6c1010260003]))) (.fork (.tip (readGen
  [0x5471b1224006] 5 133
  [0x3601f811c24101021003f026ca820202c007e04e9b040405700fc09d12080808c01f813a381010094007,
  0x820448004040eb00fc09b1208081])) (.tip (readGen [0x5470e366c006] 5 133
  [0x274a820206d008204e8e04040a9010409500080811e020811200101016004202547021200102009c008,
  0x820470004040f4010409b2a08081d6020813a241010394041])))) (.fork (.fork (.tip (readGen
  [0x5471d1224006] 7 135
  [0x360010103b4041026ca823a24102026403f027400202049008204a9b120c080ba02081363810100ec005, 0x1f81]))
  (.tip (readGen [0x54e9d122470e366c00a] 7 135
  [0x207f808204e89043800204044807c04e95043800204044007e04700040408601040891c0018100a4006,
  0x20813a38101041403f026ca82]))) (.fork (.tip (readGen [0x1b1c38004] 4 132
  [0xe001f813a6c101031403f025470202046807e04480040407e00fc09b0008080f0020813a2410101dc006,
  0xfc0950008081])) (.tip (readGen [0x1b1c384892a54008] 6 134
  [0x23800202085007e04a8904040f9010409d1208081ee020813a6c101034003f026c4822a00102021c005,
  0x41])))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x6ca951c74006] 3 131
  [0xaa02081360010101b003f025470202033807e04e95040404000fc089000808030020813a6c101003c006,
  0xfc0950008081])) (.tip (readGen [0x1d126ca951c38008] 6 134
  [0x7e04a800404103010409d00080812c0208136001010240003]))) (.fork (.tip (readGen
  [0x1b1c38a953a74008] 4 132
  [0x5001f813a5410101a403f0274d8202032807e04d95040404f00fc09d1c08080820208112001010054007,
  0x8204e8004040dd00fc08e0008081])) (.tip (readGen [0x74a95122470e366c00a] 7 135
  [0x2086808204e95043800204044807e04a8904380020404400820448e000c080ba020811c0010100e8005,
  0x3f0274d82])))) (.fork (.fork (.tip (readGen [0x1b1c38a951224008] 4 132
  [0x20811c24101015803f025448202024808204d950404032010409d36080805e01f813a241010054008,
  0x41022400202078007e0470004040b300fc09b1208081])) (.tip (readGen [0x744891c38a95366c00a] 7
  135 [0x7e04e9b04040ff010409b1c08081da01f81365410e00081011001f811c0010100ec004]))) (.fork (.tip
  (readGen [0x151c74004] 6 134
  [0x41026c70202063808204d8004040c400fc09d00080812202081120010100d8004])) (.tip (readGen
  [0x9366c70e2a54008] 4 132
  [0x20811c001010400041026ca8202079008204d8904040f0010409d1208081de01f8136001010200005]))))) (.fork
  (.fork (.fork (.tip (readGen [0x1d1c38d9b1224008] 4 132
  [0xa601f811c24101012003f023848202016008204e8e040402300fc09b2a080804401f813a6c1010080008,
  0x3f02240020205d007e04709040407d01040951c08080])) (.tip (readGen [0x5470e366ce9d122400a] 9
  137 [0xe81826c0bf2a060800304200027c001]))) (.fork (.tip (readGen [0x151c38d9b1224008] 9
  138 [0x1f813a24101027c001])) (.tip (readGen [0x1b1c54004] 4 132
  [0xbe020813654101037404102380020206b007e0470004040bc010409d00080809e01f81120010100c8008,
  0x41025448202079008204d9504040f0010409d2a08081])))) (.fork (.fork (.tip (readGen
  [0x151c74004] 2 130
  [0x20813600101034803f026c70202026807e04480040404300fc09d36080807e0208136541010038005])) (.tip
  (readGen [0x151c6c004] 6 134
  [0x274a8202086008204a89040410a00fc08e1208081fc01f813a38101030c03f026ca8212001020170005, 0x41])))
  (.fork (.tip (readGen [0x6c70e1224006] 5 133
  [0xec01f812a381010254041025448202042008204d89040408200fc09d1208080fe020813a6c10100dc006,
  0xfc0950008081])) (.tip (readGen [0x38a95126c006] 7 135
  [0x8204e95040410d010408e12080821001f813a2410103fc03f026ca821c001020224004]))))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x74002] 1 129
  [0x20813600101018404102547020201f008204d8e040400b010408900080800c020813a6c1010008005])) (.tip
  (readGen [0x151c74489366c008] 6 134
  [0x7e04d95040410700fc09d36080820601f8136001010270003]))) (.tip (readGen [0x15366c71d1224008]
  6 134 [0x8e01f813638101027003f0274d8202042807e04d950404083010409d0008080f601f81362410100e4006,
  0xfc0890008081]))) (.fork (.tip (readGen [0x5471b3a74006] 5 133
  [0x41027400202075807e04e9b040406e010409d1c08080d401f8112001010118004])) (.tip (readGen
  [0x6c002] 5 133 [0x820470904040fc00fc09d1c080818401f812a3810102f803f026c7021200102009c004]))))
  (.fork (.fork (.tip (readGen [0xe2a54d9b1224008] 4 132
  [0x7e01f811c241010200041026c7020202b008204d950404023010409d1c0808044020813a241010024006,
  0x1040890008081])) (.tip (readGen [0x7470e366c006] 3 131
  [0x4c02081365410102940410274d8202051807e04700040406700fc08e0008080c801f811200101007800a,
  0xfc0951c08081aa020813a3810102e403f026c7020205c00820470904040ab00fc09d1c08081]))) (.fork (.tip
  (readGen [0x1d366c004] 2 130
  [0xa401f813a6c101028803f026c70202050807e04d89040407000fc08e0008080c601f8112001010070006,
  0xfc0951c08081])) (.tip (readGen [0x54709366c006] 3 131
  [0xdc01f813654101039803f026c48202071807e04e8904040e2010409b1c080815e01f812a00101022c006,
  0xfc08e0008081]))))) (.fork (.fork (.fork (.tip (readGen [0x6c71d1224006] 3 131
  [0x5601f811c24101007804102547020200c008204d950404014010409d36080802401f813a381010020008,
  0x41023800202055807e04d800404075010409b1208080])) (.tip (readGen [0x54702] 7 135
  [0xfc09b00080821002081365410900081013201f813a241010248003]))) (.fork (.tip (readGen
  [0x151c74d9b1224008] 4 132
  [0x7601f813a6c101015003f026ca8202029807e04a89040403400fc08e12080805e0208136381010088006,
  0xfc0890008081])) (.tip (readGen [0x151c6c004] 2 130
  [0xa8020813a6c101034803f026c70202052007e04a80040406b00fc0890008080a001f813a0010100fc008,
  0x41026c4820207080820470004040db010409b2a08081])))) (.fork (.fork (.tip (readGen
  [0x6c7151224006] 7 135
  [0x3a2410102180420274a821c24102017404102384820202d807e04e95040403a00f809d1c2418100a4007,
  0x1b0304a8182380bf0005f8400044807c04a9d120c0811001f81])) (.tip (readGen [0x2470e366c006] 5
  133 [0xfc09b1208081f8020812a2410102d403f027448202059007e04700040408201040891c00181009c006,
  0x8204a8e0404106]))) (.fork (.tip (readGen [0x1d126c004] 4 132
  [0x1f812a381010390041027448202060807e04e8e04040ac010408e0008080ee02081363810101c8005])) (.tip
  (readGen [0x1d126c70e2a54008] 6 134
  [0x20811c00101040c0410274a820207b808204d9504040f500fc09d00080810a02081360010101ec005])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0x38a95366ce9d122400a] 5 133
  [0x8204e800404073010409b1c080808c01f813a3810100b4041026ca823a24102009c004])) (.tip (readGen
  [0x5471d126c006] 9 137 [0x3f026ca823a00102027c001]))) (.tip (readGen [0x6c7151224006] 8
  137 [0x8204e89040408a00fc08e1208080bc01f813a5410100f0003]))) (.fork (.tip (readGen
  [0x6c70e1224006] 5 133
  [0xfc09512080810801f813a24101012803f0274d820201b807e04a890404030010409b1c24181009c007,
  0x3f02380020207e008204a8004040f6])) (.tip (readGen [0x6c71d2a54006] 7 135
  [0x7e04a8904040f800fc09b2a080819402081120010100e8003])))) (.fork (.fork (.tip (readGen
  [0x54e9d1c38d9b122400a] 8 137 [0xfc08e120808114020813a381010178002])) (.tip (readGen
  [0x153a7470e366c008] 6 134
  [0x4040c3010408e12080816c01f013a381090008100b801f013a5410900081005001f8112001010098006,
  0x41027470202082008204d95]))) (.fork (.tip (readGen [0x6c70e3a74006] 5 133
  [0x1f812a0010103800410274d820206300820470004040c200fc09d2a08080d40208112001010128005])) (.tip
  (readGen [0x151c38e9d126c008] 6 134
  [0x6020812a3810103f403f02380020207b808204e9504040ec010409d3608081d401f812a001010258008,
  0x3f025448202086007e04e89040410a010409d2a08082]))))) (.fork (.fork (.fork (.tip (readGen
  [0x1b2a5470e1224008] 4 132
  [0x1a020812a24101015804102544820202a007e04a8e040404900fc09d360808068020813a241010068008,
  0x3f025400202074007e04d89040409300fc0890008081])) (.tip (readGen [0x6ca951c24006] 8 137
  [0x10409d12080813401f812a241010178002]))) (.fork (.tip (readGen [0x74a951c38d9b122400a] 7
  135 [0x260e817e6c0c12a05f8002fc200017403f0274a820202d807e04709040403a010409d2a3818100a4005,
  0x20812a24101])) (.tip (readGen [0x5471d366c006] 5 133
  [0x20208136541010368041025448202067807e0470004040c8010409b0008080dc01f811200101015c007,
  0x8204e9b0404102010409b1208082])))) (.fork (.fork (.tip (readGen [0x74d9b1c38a95122400a] 7
  135 [0x820448004040ca010409b12080807602081365410100e8003])) (.tip (readGen [0xe366c004] 4
  132 [0x7e01f812a3810102f004102747020205d00820470904040b100fc08e0008080f001f813a2410101c8007,
  0x8204d8e04040c100fc09b2a08081]))) (.fork (.tip (readGen [0x1b1c74484] 6 134
  [0x1f812a0010103d403f025470202048007e04e80040408300fc09b2a08080f6020813a0010100e0005])) (.tip
  (readGen [0x6c70e2a54006] 7 135
  [0x8204700040410800fc09d1208081f4020813a6c101032803f026ca8212001020224004]))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0x24002] 1 129
  [0x2081360010101bc041025470202021008204d89040401b010409b1c080802001f813a241010018005])) (.tip
  (readGen [0x1d125470e366c008] 8 136
  [0x41026ca8202084807e04e80040409e00f80953a001810268003]))) (.tip (readGen
  [0x6c70e2a54e9d122400a] 7 135
  [0x3f02740020207d007e04e8e040409d010409b2a080810c01f813a6c10100ec004]))) (.fork (.tip
  (readGen [0x5470e366ce9d122400a] 5 133
  [0x2744820202c008204d950404046010409d2a080806a021012a3811d12081004e020813a381010058006,
  0x20813a001010394041])) (.tip (readGen [0x74d9b1c38006] 5 133
  [0x7e04a8004040c8010409b00080818c01f81120010100dc003])))) (.fork (.fork (.tip (readGen
  [0x153a7471b1224008] 6 134
  [0x1f811200101030c03f023848202042808204e8e040405a00fc08e12080809601f8136541010098005])) (.tip
  (readGen [0x1d1c38a95366c008] 4 132
  [0x76020811c2410102c003f0274d8202054007e04d9504040a7010408e0008080ca01f8112001010088008,
  0x3f026c7020206c808204e8e04040bf00fc09b1c08081]))) (.fork (.tip (readGen [0x54d9b1c74006] 5
  133 [0x20811c00101030003f02740020203d008204d8e040406e00fc09d3608080d402081120010100b4005]))
  (.tip (readGen [0x1d125470e366c008] 6 134
  [0xfc09b2a08081d801f813a5410103a803f02747020205b007e04a80040409001040893a001810170006,
  0x7e0470004040f5]))))) (.fork (.fork (.fork (.tip (readGen [0x6c70e2a54e9d122400a] 5 133
  [0x9401f813a381010118041027448202018008204e9b040402d00fc08e12080804a0208136541010058008,
  0x3f02740020207880820470004040b4010409d2a08080])) (.tip (readGen [0x1b2a5470e1224008] 6 134
  [0x3f025400202085008204d890404097010409d12080812c01f812a241010168004]))) (.fork (.tip
  (readGen [0x1d2a5471b1224008] 6 134
  [0x2544820204b007e04709040405f010409d2a08080b4020813a6c10101640410274d822a3810200a0006,
  0x1f811200101043003f])) (.tip (readGen [0x1d2a5470e366c008] 4 132
  [0xb201f813a6c101035c03f0274a820206b007e04a8e04040a700fc0950008080da01f811200101014c008,
  0x4102544820207380820470004040df00fc09b2a08081])))) (.fork (.fork (.tip (readGen
  [0x1b2a5471d1224008] 6 134
  [0x10409d000808120020813a544830202e007e04a89040405901040951c080807002081365410100d8007,
  0x41025400202075007e04e890404097])) (.tip (readGen [0x15122470e366c008] 6 134
  [0x3a54101033804102744820205b008204a89043800204043807a0448e000c080b801f811c0010100c4007,
  0x8204709040410400fc09b2a08081fc01f81]))) (.fork (.tip (readGen [0x1d1224d9b1c38008] 4 132
  [0x1f812a0010103bc041026c48202062807e04a8e040408c00fc09b0008080fa01f813a6c10101dc005])) (.tip
  (readGen [0x6c71d1254006] 7 135
  [0xfc08e00080820a02081365410103e80410274a820207c008404a9d000c08110020813a001010218005]))))))
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x1b2a54704] 2 130
  [0x1f812a001010350041026c00202035807e04a8e040406600fc08900080802e020813a001010038005])) (.tip
  (readGen [0xe3a74a95126c008] 8 136 [0x3f0274d821c0010200f0001]))) (.tip (readGen
  [0x6ca951c38006] 5 133 [0x3f0254002020810082044800404095010409b00080811e01f813a241010238004])))
  (.fork (.tip (readGen [0x54d9b1c74006] 3 131
  [0xb801f811c00101029403f026ca8202033808204e9b040404e0104089000808028020813a381010010006,
  0x10409b0008081])) (.tip (readGen [0xe2a5449d366c008] 6 134
  [0x1f813a6c10103f803f026ca8202067007e0470904040c4010409b12080815c020811c0010100e4005])))) (.fork
  (.fork (.tip (readGen [0x15366c71d1224008] 6 134
  [0x47448204043808204e80040407b010409d36080809601f81363810100d8041026ca821c2410200a0006,
  0x3f023800202057007e04d95])) (.tip (readGen [0x1d122470e366c008] 6 134
  [0x365410102b803f02744821c00102021c03f023800202041808204700040403801040891c0018100a0007,
  0x8204a8e04040ea010409d2a080816c01f81]))) (.fork (.tip (readGen [0x6ca951c74006] 5 133
  [0x1f812a001010368041025470202063007e04e80040408f00fc09b2a08080dc02081120010100d4005])) (.tip
  (readGen [0x151c74489366c008] 8 136
  [0x410274d8202084807e0470004040fb00fc09536001810268003]))))) (.fork (.fork (.fork (.tip
  (readGen [0x38d9b1224006] 3 131
  [0xa401f811c24101011c03f026ca8202010807e04d8e040401f00fc09d1c080803c01f813a241010020008,
  0x3f02240020205c807e04709040407c01040951c08080])) (.tip (readGen [0x151c6ce9d1224008] 8 136
  [0xfc09d00080821201f8136541010278002]))) (.fork (.tip (readGen [0x74a951c38d9b122400a] 8
  137 [0x7e04a89040409a010409d2a08080bc01f811c2410100f0003])) (.tip (readGen
  [0x6c70e2a54006] 5 133
  [0xe201f813a54101038003f02380020205f007e04d80040407a00fc09d0008080d401f81120010100c0008,
  0x3f023800202081007e04d9504040f4010409d1208081])))) (.fork (.fork (.tip (readGen [0x54702] 1
  129 [0x20813600101034403f026c70202026007e04480040404200fc09d00080807c0208136541010034005]))
  (.tip (readGen [0x1d2a5470e366c008] 6 134
  [0x4040ce010408e00080819202081365410103100410274a82120010201700410254702120010200a0008,
  0xfc09d360808218020812a24101041c03f025448202075007e04709]))) (.fork (.tip (readGen
  [0x6c71d1224006] 5 133
  [0x8c01f812a381010250041026ca8202040808204e9b040407f010409d0008080f201f81362410100dc007,
  0x7e04a8004040f301040890008081])) (.tip (readGen [0x38e9d126c006] 7 135
  [0x8204a89040410d01040951c080821601f813a5410103fc03f0274d821c001020220004])))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x38d9b3a74006] 3 131
  [0x7201f813a00101029803f027470202032008204a8e040404001040890008080100208136541010010006,
  0x10409d0008081])) (.tip (readGen [0x5471d126c006] 7 135
  [0x3f0274a8202085808204d95040410500fc09d00080813a0208136001010248004]))) (.tip (readGen
  [0x6c71d1224006] 7 135
  [0x8204a8e04040983a05f9b0304a817e000bf080008800fc09d2a080810c01f812a2410100e8004]))) (.fork (.tip
  (readGen [0x5471d1224006] 3 131
  [0x20813600101038803f026c48202028808204e9b040404400fc09b2a080803001f8136381010050005])) (.tip
  (readGen [0x54e9d1c6c006] 7 135
  [0xfc09d1c0808210020811c2410103fc03f026ca82120010200a4003])))) (.fork (.fork (.tip (readGen
  [0x38d9b1224006] 5 133
  [0x7e04709040408201040951c08080b06c0bf2a0608e030400182100004e01f813a381010090004])) (.tip
  (readGen [0x1d1c6c004] 4 132
  [0x74020811c2410102b00410274a8202054008204e9b04040a700fc08e0008080d201f8112001010080008,
  0x3f02547020206b807e04e8e04040c100fc09d3608081]))) (.fork (.tip (readGen [0x74d9b1c38006] 3
  131 [0xea020812a3810101b00410274d8202034008204d800404067010409b0008080c802081120010100ac009,
  0x1f812a00101037004102380020205c007e04e9b040407600fc09b1208080])) (.tip (readGen
  [0x151c6c004] 4 132
  [0xc802081363810102fc041026ca820205e008204e9b04040bb010408e12080816601f812a001010234008,
  0x3f023800202078007e04a8904040e8010409d1208081]))))) (.fork (.fork (.fork (.tip (readGen
  [0x54d9b1c24006] 3 131
  [0xdc020811c0010102bc041026ca8202023808204d89040402e00fc08e12080804201f813a241010050006,
  0xfc09b0008081])) (.tip (readGen [0x6ca951c24006] 5 133
  [0x1f812a00101041803f026ca820204d807e04d89040409500fc09d12080812801f811200101023c005]))) (.fork
  (.tip (readGen [0x74a951c38d9b122400a] 5 133
  [0x10409d3608080aa01f812a2410100d403f023848202019807c04a9d1c0c0804e020812a381010090009,
  0xfc08900080817a01f812a24101025003f0274a820202c008204d950404057])) (.tip (readGen
  [0x151c6c004] 4 132
  [0xae0208136541010358041026c7020205f807e04e8e04040a800fc09500080811a01f8112001010150008,
  0x4102744820207200820470004040dd010409d2a08081])))) (.fork (.fork (.tip (readGen
  [0x1b1c74a951224008] 6 134
  [0x10408e1208080b201f81365410100e403f02544820201c008204e95040403100fc0951c2418100a0009,
  0x10408e00080819c01f811200101032403f025448202041807e04e9b040405f])) (.tip (readGen
  [0x38a95126c006] 5 133
  [0xf8020811c2410103ac0410274d8202066807e04d9504040b500fc09d12080816801f811c001010210007,
  0x8204709040410201040951208081]))) (.fork (.tip (readGen [0x1d1238a95366c008] 6 134
  [0x7e04d8e04040ec00fc09d1c080815c020811c0010101ec003])) (.tip (readGen [0x1b1c744892a54008]
  6 134 [0xe01f813a6c10103dc03f0274a820207a807e04d8904040d000fc09512080819201f812a00101020c006,
  0x10408e0008082])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x1b1c74004] 2 130
  [0xc6020813654101013403f022400202008807e04a8e040400e00fc09d36080801801f813a38101000c007,
  0x820470004040a1010409b0008080])) (.tip (readGen [0x151c38e9d126c008] 8 136
  [0x20813a54101042403f0274d822a001020268002]))) (.tip (readGen [0x9366ca951c38008] 4 132
  [0x3f025400202080008204d800404093010409b12080811a020813a241010230004]))) (.fork (.tip
  (readGen [0x6c70e2a54e9d122400a] 7 135
  [0x4040ff010409d0008081f402081365411d120810112020813a6c10100ec041026ca821c2410200a4005,
  0x7e04700])) (.tip (readGen [0xe126c004] 4 132
  [0x9801f811c24101030403f025448202059807e04d8904040b1010409d12080815801f811c0010101f8007,
  0x8204a8e04040e8010409d3608081])))) (.fork (.fork (.tip (readGen [0x1d366c70e1224008] 4 132
  [0xfa01f813a6c101012403f026c48202024007e04a8e040403400fc09512080805e01f81362410100b0009,
  0x20811c001010330041022400202062807e04e9b040407e00fc09b1208080])) (.tip (readGen
  [0x1d122470e366c008] 4 132
  [0x9801f811c2410102e803f026ca8202058007e04e9b04040ac00fc08e0008080fa020813a3810101c8007,
  0x8204a8e04040e700fc09b1208081]))) (.fork (.tip (readGen [0x6ca951c38006] 3 131
  [0xb001f813624101022c03f0274d8202036007e04a8e040406800fc08900080803201f813a00101003c006,
  0xfc0950008081])) (.tip (readGen [0x151c6c004] 6 134
  [0x27448202076008204e9b04040c400fc09d1c080818601f813600101024403f026ca8212001020170006,
  0x1f811c0010103e4041]))))) (.fork (.fork (.fork (.tip (readGen [0x1b1224004] 2 130
  [0x6e020812a38101014003f023848202015008204d8e040401d010409d36080803801f813a24101001c006,
  0xfc0890008081])) (.tip (readGen [0x151c24004] 6 134
  [0x4102744820204e007e04d95040409700fc0890008081220208136241010168004]))) (.fork (.tip
  (readGen [0x151c38d9b1224008] 8 136
  [0x7e04e89040409e00fc08e3a241810228d8182540bf1c0608002fc20001780410274a821c2410200f0004, 0x0]))
  (.tip (readGen [0x6c70e2a54006] 3 131
  [0xb801f811c001010360041023800202069807e04a80040406800fc09d00080809c01f81120010100b8009,
  0x2081362410103b803f023800202071807e04d9504040de00fc09d3608081])))) (.fork (.fork (.tip
  (readGen [0x15366c71d1224008] 8 136 [0x7e04d8004040fb0104095362418100f0002])) (.tip
  (readGen [0x5471d366c006] 5 133
  [0x9e01f811c241010334041023800202064008204d8e04040c0010409d36080817c02081365410102f4006,
  0xfc0951208081]))) (.fork (.tip (readGen [0x54d9b1c74486] 7 135
  [0x7e04d8004040fa00fc09b1c080812401f81365411d00081011001f813a0010100ec004])) (.tip (readGen
  [0x74489366c70e2a5400a] 9 137 []))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x6ce9d1224006] 3 131
  [0x20813a0010101c4041025470202022008204e89040401f010409d1c080802401f8136381010020005])) (.tip
  (readGen [0x744892a5470e366c00a] 7 135
  [0x8204e9b040410b00fc09d2a080820a020812a001010260003]))) (.tip (readGen [0x1b1c24004] 7 136
  [0x7e04a8e0404099010409512080811201f813a241010220003]))) (.fork (.tip (readGen
  [0x1b1c24004] 4 132
  [0xe401f811c0010102c4041026c48202024808204e89040404800fc095120808064020811c24101008c006,
  0x1040950008081])) (.tip (readGen [0x54d9b1c74006] 7 135
  [0xfc09b00080819401f81120010100ec002])))) (.fork (.fork (.tip (readGen [0x38d9b1224006] 6
  135 [0x7e04709040408701040951c08080b8020813a3810100a0003])) (.tip (readGen
  [0x7470e366c006] 5 133
  [0xb4020813a6c101030803f02547020205e80820470904040b200fc09d2a080815201f8112001010090006,
  0xfc0951c08081]))) (.fork (.tip (readGen [0x1b1c74004] 4 132
  [0xbe0208136001010314041023800202053807e04e9b040406900fc09d2a080809e0208112001010120006,
  0xfc0950008081])) (.tip (readGen [0x744892a5470e366c00a] 5 133
  [0xd2020813a541010394041026c48202067807e04a8904040bd01040951c080816401f812a001010250008,
  0x41026ca8202080807e0470004040f3010409d3608081]))))) (.fork (.fork (.fork (.tip (readGen
  [0x6ca951c24006] 3 131
  [0xcc01f813600101022c041025448202029007e04a8e040404700fc09b12080803201f813a241010060006,
  0xfc0950008081])) (.tip (readGen [0x6ca951c24006] 7 135
  [0xd8182540bf1205f8002fc200026403f02744820204c008204a8e120c08112020812a24101016c004]))) (.fork
  (.tip (readGen [0x151c74d9b1224008] 6 134
  [0x10409b3a54181017003f0274d820202d007e04d95040405900fc08e12080807202081362410100d8007,
  0x41022400202062007e04d89040409c])) (.tip (readGen [0x74a951c6c006] 5 133
  [0xd6020812a2410103a4041023800202070007e04e9b04040da00fc0951c080818401f8112001010154007,
  0x7e04e95040410200fc09d2a08081])))) (.fork (.fork (.tip (readGen [0x1d366c70e1224008] 6 134
  [0x8204a8004040d000fc09512080807201f81362410100e0003])) (.tip (readGen [0x6c002] 3 131
  [0xc601f811c24101032c03f026c7020205c807e04e9b04040b8010408e0008080ec01f813a2410101c4006,
  0xfc0951c08081]))) (.fork (.tip (readGen [0x7449b1c38006] 5 133
  [0x3f025400202078807e04a8e040408e00fc09d0008080fe01f81360010101e4004])) (.tip (readGen
  [0x6c70e3a744892a5400a] 7 135
  [0x8204700040410b00fc09d2a08081f401f813a6c10103e003f0274d822a001020220004])))))) (.fork (.fork
  (.fork (.fork (.tip (readGen [0x1b2a5470e3a74008] 4 132
  [0xae020813a0010102340410274d8202036807e04a8e040406900fc09d2a080808201f8112001010068006,
  0xfc0950008081])) (.tip (readGen [0x1b2a54704] 6 134
  [0x41025400202082007e044800404097010409b2a0808122020813a241010240004]))) (.fork (.tip
  (readGen [0x6c7153a74006] 5 133
  [0x1f813a0010103d003f0274a8202063007e0470004040a9010409b2a08080d40208112001010058005])) (.tip
  (readGen [0x151c3849d366c008] 6 134
  [0x20813a6c1010428041026c48202083807e04d8904040ea00fc08e0008081a0020812a241010310005])))) (.fork
  (.fork (.tip (readGen [0x74d9b1c38a95122400a] 5 133
  [0x2020811c24101015c03f02544820201b808204d950404033010409d36080806002081362410100b4008,
  0x41023800202066807e0448004040c800fc09b1208081])) (.tip (readGen [0x91c38a95366c008] 4 132
  [0x20811c2410102fc041026c48202059808204d9504040b1010409d12080816001f811c001010200006,
  0x10409b1c08082]))) (.fork (.tip (readGen [0x9366c004] 2 130
  [0x1f812a381010384041026c4820205b807e04d8e04040aa010408e0008080e8020813a2410101c0005])) (.tip
  (readGen [0x74489366c70e2a5400a] 5 133
  [0x20811c001010404041026ca8202079808204e9b04040f100fc09b12080819001f8136001010204005]))))) (.fork
  (.fork (.fork (.tip (readGen [0x1b1224004] 4 132
  [0x8201f811c2410101f804102547020202a007e04709040404900fc09b1c0808046020813a381010080006,
  0xfc0890008081])) (.tip (readGen [0x5470e366ce9d122400a] 10 139 []))) (.fork (.tip
  (readGen [0x6c70e3a74a95122400a] 7 135
  [0x2086808204e9b2a0c0811201f813a6c115120810110020813a6c10e1208100ba01f813a6c10100e8005,
  0x3f0238002])) (.tip (readGen [0x6c71d2a54006] 5 133
  [0xc001f811c00101036803f026ca8202064008204a8004040c600fc08e00080817a01f81120010100cc008,
  0x410274a820207a008204a8904040f3010409d3608081])))) (.fork (.fork (.tip (readGen
  [0x5471b3a74006] 3 131
  [0xa601f813a38101013803f022400202022007e04d950404040010409d2a080801e01f8136381010010006,
  0x10409d0008081])) (.tip (readGen [0x38a95366c006] 5 133
  [0x26c70202075807e04e8e04040c0010408e0008080f401f813a2410101cc03f026ca821200102009c005, 0x3f])))
  (.fork (.tip (readGen [0x1b1c38e9d1224008] 6 134
  [0x1f812a0010103dc03f02547020204b008204e950404085010409d36080810601f813a6c10100e0005])) (.tip
  (readGen [0xe2a54e9d126c008] 8 136 [0x20813a38101042403f026ca821c001020228002]))))))))))

/-- The kept slots of step 15. -/
noncomputable def step15Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 0 1 [])) (.tip (readKept 504 1 []))) (.tip (readKept 229 1 []))) (.fork (.tip (readKept
  117 1 [0x41020006800fc080018c002])) (.tip (readKept 415 1
  [0x410274a8202051007e04700040408e010408e00080809e020812a381010110004])))) (.fork (.fork (.tip
  (readKept 72 1 [0xfc09e1c080814001f813c381010250002])) (.tip (readKept 324 1
  [0x20813c741010064001]))) (.fork (.tip (readKept 190 1
  [0xfc0951c08080fc01f813a6c10101f003f02000680104080018c004])) (.tip (readKept 462 1
  [0x8204a80040404f0104080003c002]))))) (.fork (.fork (.fork (.fork (.tip (readKept 36 1
  [0x1040800040001])) (.tip (readKept 560 1 [0x20813c741010210001]))) (.tip (readKept 271 1
  [0x20813c741010190001]))) (.fork (.tip (readKept 167 1 [0xfc09d2a080814c01f812a001010270002]))
  (.tip (readKept 440 1 [0x10409d2a080814801f813a381010284002])))) (.fork (.fork (.tip (readKept 94
  1 [0x1f813c381010014001])) (.tip (readKept 380 1 []))) (.fork (.tip (readKept 209 1 [])) (.tip
  (readKept 486 1 [0xfc08001e0001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 24 1
  [])) (.tip (readKept 524 1 [0x20813c74101028c001]))) (.tip (readKept 239 1 []))) (.fork (.tip
  (readKept 140 1 [])) (.tip (readKept 431 1 [0x1f813c741010124001])))) (.fork (.fork (.tip
  (readKept 81 1 [])) (.tip (readKept 372 1 []))) (.fork (.tip (readKept 199 1
  [0x10409e3608080b801f813c6c101006c002])) (.tip (readKept 477 1
  [0x1f813c6c11500081011601f813c6c1010034002]))))) (.fork (.fork (.fork (.fork (.tip (readKept 64 1
  [0x7e04e9b04040a700fc09d2a08080a2020813a001010064003])) (.tip (readKept 591 1
  [0x20813c7410100dc001]))) (.tip (readKept 300 1 [0x20813a6c1010254041020009201040800188003])))
  (.fork (.tip (readKept 181 1 [0x20813c00101027c001])) (.tip (readKept 453 1
  [0x1f813c6c1010070001])))) (.fork (.fork (.tip (readKept 108 1 [0x1f813c6c101024c001])) (.tip
  (readKept 389 1 []))) (.fork (.tip (readKept 219 1 [0x1f813c6c101008c001])) (.tip (readKept 496 1
  [0x41020009900fc08001c0002]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 7 1
  [0x1f813c001010118001])) (.tip (readKept 509 1 [0x20813c5410101e4001]))) (.tip (readKept 233 1
  []))) (.fork (.tip (readKept 131 1 [0x7e04d9e2a0c0811601f813c6c1010054002])) (.tip (readKept 422 1
  [0x20813c741010288001])))) (.fork (.fork (.tip (readKept 77 1 [0xfc0800074001])) (.tip (readKept
  344 1 [0x20813c7410100c4001]))) (.fork (.tip (readKept 195 1 [0x1f813c5410100c4001])) (.tip
  (readKept 469 1 [0x1f813c6c1010260001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 55 1
  [0xfc08000ac001])) (.tip (readKept 580 1 [0x41025470202052007e04e9504040a100fc0800134003]))) (.tip
  (readKept 291 1 []))) (.fork (.tip (readKept 176 1 [])) (.tip (readKept 446 1 [])))) (.fork (.fork
  (.tip (readKept 98 1 [0xfc09e36080814001f813c6c1010250002])) (.tip (readKept 384 1 []))) (.fork
  (.tip (readKept 215 1 [])) (.tip (readKept 492 1 [])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 30 1 [])) (.tip (readKept 537 1 [0x20813c741010168001]))) (.tip (readKept 245 1
  [0x20813c001010170001]))) (.fork (.tip (readKept 148 1 [0x20813c001010144001])) (.tip (readKept
  436 1 [0xfc0800278001])))) (.fork (.fork (.tip (readKept 88 1
  [0x20813a5411e1c0810116020813c3810100bc002])) (.tip (readKept 376 1 [0xfc08000d0001]))) (.fork
  (.tip (readKept 203 1 [0x1f813c541010068001])) (.tip (readKept 481 1 [0x1f813c6c10101ac001])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 68 1 [])) (.tip (readKept 611 1
  [0x20813c74101001c001]))) (.tip (readKept 312 1 [0xfc0951c080800c020813a541010014002]))) (.fork
  (.tip (readKept 186 1 [])) (.tip (readKept 457 1 [])))) (.fork (.fork (.tip (readKept 112 1
  [0x8204e9e2a0c08116020813c7410100bc002])) (.tip (readKept 407 1 []))) (.fork (.tip (readKept 223 1
  [0x20813c6c1010128001])) (.tip (readKept 500 1 [0xfc0800104001])))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readKept 3 1 [0x1f813c001010038001])) (.tip (readKept 506 1
  [0x7e04a80040407e010408001b4002]))) (.tip (readKept 231 1 []))) (.fork (.tip (readKept 126 1 []))
  (.tip (readKept 420 1
  [0x1f813654101028803f02380020203b008204e8e040405b010409d1c08080b4020813a6c1010160005])))) (.fork
  (.fork (.tip (readKept 74 1 [])) (.tip (readKept 334 1 [0x20813c741010044001]))) (.fork (.tip
  (readKept 192 1 [0x20813a5410101f0001])) (.tip (readKept 465 1 [0x20813c6c1010004001]))))) (.fork
  (.fork (.fork (.fork (.tip (readKept 43 1
  [0x410274d8202050008204e95040409f010408e00080810c01f813a001010090004])) (.tip (readKept 565 1
  [0x20813c7410101e4001]))) (.tip (readKept 281 1 [0x20813c741010250001]))) (.fork (.tip (readKept
  169 1 [])) (.tip (readKept 443 1 [0x20813c741010058001])))) (.fork (.fork (.tip (readKept 96 1
  [])) (.tip (readKept 382 1 [0xfc0800164001]))) (.fork (.tip (readKept 211 1
  [0x1f813c541010018001])) (.tip (readKept 489 1 [0x1f813c74101026c001])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readKept 27 1 [0x1f813c0010101c4001])) (.tip (readKept 529 1 []))) (.tip
  (readKept 241 1 [0x1f813c6c1010060001]))) (.fork (.tip (readKept 144 1 [0x20813c001010174001]))
  (.tip (readKept 434 1 [0x1f8136381010200001])))) (.fork (.fork (.tip (readKept 84 1
  [0xfc09e1c080811c020813c38101013c002])) (.tip (readKept 374 1 [0x10408000cc001]))) (.fork (.tip
  (readKept 201 1 [])) (.tip (readKept 479 1 []))))) (.fork (.fork (.fork (.fork (.tip (readKept 66
  1 [0x1f813c741010078001])) (.tip (readKept 601 1 [0x20813c74101010c001]))) (.tip (readKept 308 1
  [0xfc0800274001]))) (.fork (.tip (readKept 184 1 [0x10408000b4001])) (.tip (readKept 455 1 []))))
  (.fork (.fork (.tip (readKept 110 1 [0xfc09e3a080811a01f813c7410101d8002])) (.tip (readKept 393 1
  []))) (.fork (.tip (readKept 221 1 [])) (.tip (readKept 498 1 []))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.tip (readKept 10 1 [0x1040800008001])) (.tip (readKept 515 1
  [0xfc0800220001]))) (.tip (readKept 237 1 [0x20813c001010234001]))) (.fork (.tip (readKept 138 1
  [])) (.tip (readKept 428 1 [0x1f813638101015c001])))) (.fork (.fork (.tip (readKept 79 1
  [0x3f020006700fc0800180002])) (.tip (readKept 354 1 [0x20813c741010018001]))) (.fork (.tip
  (readKept 197 1 [0x20813c741010144001])) (.tip (readKept 473 1 []))))) (.fork (.fork (.fork (.fork
  (.tip (readKept 60 1 [0x1040800140001])) (.tip (readKept 584 1
  [0xfc0951c0808026020813a541010048002]))) (.tip (readKept 295 1 [0x1040800230001]))) (.fork (.tip
  (readKept 178 1 [0x10408000b0001])) (.tip (readKept 449 1 [])))) (.fork (.fork (.tip (readKept 106
  1 [0x1f813c74101027c001])) (.tip (readKept 387 1 []))) (.fork (.tip (readKept 217 1 [])) (.tip
  (readKept 494 1 [0x1040800138001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 33 1
  [0x20813c0010101ec001])) (.tip (readKept 550 1 [0x20813c741010208001]))) (.tip (readKept 261 1
  [0x20813c741010128001]))) (.fork (.tip (readKept 150 1 [0x20813c741010080001])) (.tip (readKept
  438 1 [0x3f0274d8202052007e040013201f812a3810101a4003])))) (.fork (.fork (.tip (readKept 90 1 []))
  (.tip (readKept 378 1 [0x3f020007700fc08e0008080e401f813a6c101015c003]))) (.fork (.tip (readKept
  207 1 [0x7e04e9e1c0c0800a01f813c74101000c002])) (.tip (readKept 484 1 []))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 70 1 [0x20813c741010118001])) (.tip (readKept 621 1
  [0x1f813c54101004c001]))) (.tip (readKept 314 1 [0x20813c741010014001]))) (.fork (.tip (readKept
  188 1 [0x10408000ec001])) (.tip (readKept 460 1 [0x208136001010254001])))) (.fork (.fork (.tip
  (readKept 114 1 [0x1f813c741010298001])) (.tip (readKept 411 1 [0x1040800258001]))) (.fork (.tip
  (readKept 227 1 [0x1f813c00101024c001])) (.tip (readKept 502 1 [0x1040800244001]))))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 1 1 [])) (.tip (readKept 505 1
  []))) (.tip (readKept 230 1 [0xfc08001f4001]))) (.fork (.tip (readKept 118 1
  [0xfc09e36080814e01f813c6c1010158002])) (.tip (readKept 417 1 [])))) (.fork (.fork (.tip (readKept
  73 1 [0x20813a3810101c8001])) (.tip (readKept 329 1 [0x20813c7410100c0001]))) (.fork (.tip
  (readKept 191 1 [0x10409e2a080814e020813c541010158002])) (.tip (readKept 463 1
  [0x8204a9e000c08116020813c541010034002]))))) (.fork (.fork (.fork (.fork (.tip (readKept 37 1
  [0x20813c7410101c4001])) (.tip (readKept 564 1 [0x41023800202052007e0400112020812a001010178003])))
  (.tip (readKept 276 1 [0x20813c74101014c001]))) (.fork (.tip (readKept 168 1 [0x1040800184001]))
  (.tip (readKept 441 1 [])))) (.fork (.fork (.tip (readKept 95 1 [0xfc08000e8001])) (.tip (readKept
  381 1 []))) (.fork (.tip (readKept 210 1 [0x7e04a8e040408b010408000c8002])) (.tip (readKept 487 1
  [0x20813c54101028c001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 25 1 [])) (.tip
  (readKept 528 1 [0x820400120020812a0010101f0002]))) (.tip (readKept 240 1 [0x1040800094001])))
  (.fork (.tip (readKept 142 1 [0x1f813c001010080001])) (.tip (readKept 433 1
  [0x20813c381010260001])))) (.fork (.fork (.tip (readKept 82 1 [])) (.tip (readKept 373 1 [])))
  (.fork (.tip (readKept 200 1 [])) (.tip (readKept 478 1 []))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 65 1 [0x1040800020001])) (.tip (readKept 596 1 [0x20813c74101016c001]))) (.tip (readKept
  301 1 [0x20813c7410101d8001]))) (.fork (.tip (readKept 183 1 [0x1f813c001010298001])) (.tip
  (readKept 454 1 [])))) (.fork (.fork (.tip (readKept 109 1
  [0x41023800202050807e0400124020813a541010178003])) (.tip (readKept 391 1 [0x20813c381010288001])))
  (.fork (.tip (readKept 220 1 [])) (.tip (readKept 497 1 [0x20813c541010294001]))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readKept 9 1 [0x20813c0010100e4001])) (.tip (readKept
  511 1 [0x20813c7410101ac001]))) (.tip (readKept 235 1 []))) (.fork (.tip (readKept 133 1 []))
  (.tip (readKept 427 1 [0x20813c741010120001])))) (.fork (.fork (.tip (readKept 78 1
  [0x20813c7410100e4001])) (.tip (readKept 349 1 [0x20813c741010068001]))) (.fork (.tip (readKept
  196 1 [0xfc080011c001])) (.tip (readKept 471 1 [0x20813c6c1010160001]))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 56 1 [0x20813c7410101ec001])) (.tip (readKept 581 1 []))) (.tip (readKept
  294 1 [0x1f813654101023803f0274d820203b008204e800404053010409b2a080809e01f813638101006c005])))
  (.fork (.tip (readKept 177 1 [])) (.tip (readKept 447 1 [])))) (.fork (.fork (.tip (readKept 105 1
  [0x10408001d0001])) (.tip (readKept 385 1 []))) (.fork (.tip (readKept 216 1 [])) (.tip (readKept
  493 1 [])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 31 1 [])) (.tip (readKept 545 1
  [0x20813c7410101b0001]))) (.tip (readKept 247 1 [0x20813c74101008c001]))) (.fork (.tip (readKept
  149 1 [0x1040800024001])) (.tip (readKept 437 1 [0x1f813c74101026c001])))) (.fork (.fork (.tip
  (readKept 89 1 [])) (.tip (readKept 377 1 [0x20813c741010120001]))) (.fork (.tip (readKept 205 1
  [0x20813c74101002c001])) (.tip (readKept 483 1 [0x20813c741010268001]))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 69 1 [0x10408000a8001])) (.tip (readKept 616 1 [0x20813c74101004c001])))
  (.tip (readKept 313 1 [0x7e04e95040408b01040800050002]))) (.fork (.tip (readKept 187 1 [])) (.tip
  (readKept 459 1 [0x2081365411e000810116020813c001010054002])))) (.fork (.fork (.tip (readKept 113
  1 [0x7e04e95040407e00fc080017c002])) (.tip (readKept 410 1
  [0xfc09b1c080806e01f813a381010058002]))) (.fork (.tip (readKept 225 1 [0x20813c001010280001]))
  (.tip (readKept 501 1 [0x20813c6c10101b0001])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readKept 5 1 [0x20813c001010078001])) (.tip (readKept 507 1
  [0x1f813c541010270001]))) (.tip (readKept 232 1 []))) (.fork (.tip (readKept 129 1
  [0xd8182000bf040008b010409b2a080802a01f812a001010034003])) (.tip (readKept 421 1
  [0x3f026ca8202050807e040012e01f813a5410101a4003])))) (.fork (.fork (.tip (readKept 76 1
  [0x20813c381010198001])) (.tip (readKept 339 1 [0x20813c741010158001]))) (.fork (.tip (readKept
  193 1 [])) (.tip (readKept 467 1 [0x20813c741010218001]))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 45 1 [0x20813c7410101e8001])) (.tip (readKept 573 1 [0x20813c741010108001]))) (.tip
  (readKept 286 1 [0x20813c741010198001]))) (.fork (.tip (readKept 172 1
  [0x10409d2a080811a020812a0010101e4002])) (.tip (readKept 445 1 [0x20813c381010160001])))) (.fork
  (.fork (.tip (readKept 97 1 [0x8204000fa020810003a808204700040405701040800150004])) (.tip
  (readKept 383 1 []))) (.fork (.tip (readKept 213 1 [0x20813c741010000001])) (.tip (readKept 491 1
  [])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 29 1 [])) (.tip (readKept 532 1
  [0x20813a6c101029403f02380020203c808204e95040405b010409d2a08080b401f812a0010100c4005]))) (.tip
  (readKept 243 1 [0x1f813c00101029c001]))) (.fork (.tip (readKept 146 1 [0x1f813c001010214001]))
  (.tip (readKept 435 1 [])))) (.fork (.fork (.tip (readKept 86 1
  [0xfc09e1c080811a01f813c3810101d8002])) (.tip (readKept 375 1 []))) (.fork (.tip (readKept 202 1
  [0x8204000fe01f812a38101013c002])) (.tip (readKept 480 1 [0x10408000d8001]))))) (.fork (.fork
  (.fork (.fork (.tip (readKept 67 1 [])) (.tip (readKept 606 1 [0x20813c741010110001]))) (.tip
  (readKept 309 1 []))) (.fork (.tip (readKept 185 1 [0x1f813c741010174001])) (.tip (readKept 456 1
  [0x8204d95040409500fc08001cc002])))) (.fork (.fork (.tip (readKept 111 1
  [0x3e0274a820204e807e04e95040404f00fc080007c003])) (.tip (readKept 396 1
  [0x41025470202051807e04700040409400fc09d36080810c020813a381010124004]))) (.fork (.tip (readKept
  222 1 [0xfc080005c001])) (.tip (readKept 499 1 []))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readKept 11 1 [0x20813c741010038001])) (.tip (readKept 516 1 [0x20813c741010268001])))
  (.tip (readKept 238 1 []))) (.fork (.tip (readKept 139 1 [])) (.tip (readKept 429 1 [])))) (.fork
  (.fork (.tip (readKept 80 1 [0x1f813c38101024c001])) (.tip (readKept 359 1
  [0x20813c74101006c001]))) (.fork (.tip (readKept 198 1
  [0x1f8136381010254041020002700fc0800088003])) (.tip (readKept 475 1
  [0xfc09e36080814a020813c6c1010110002]))))) (.fork (.fork (.fork (.fork (.tip (readKept 61 1 []))
  (.tip (readKept 586 1 [0x20813c741010048001]))) (.tip (readKept 296 1
  [0x10409e3a080811c01f813c74101013c002]))) (.fork (.tip (readKept 179 1 [0x1f813c0010101e8001]))
  (.tip (readKept 451 1 [0x1f813c381010048001])))) (.fork (.fork (.tip (readKept 107 1
  [0x10408e00080810002081365410101f803f020006700fc0800180004])) (.tip (readKept 388 1
  [0x82040011e020813a6c1010200002]))) (.fork (.tip (readKept 218 1 [0x1040800028001])) (.tip
  (readKept 495 1 [0x1f813c6c10100dc001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 35
  1 [])) (.tip (readKept 555 1 [0x20813c741010270001]))) (.tip (readKept 266 1
  [0x20813c741010090001]))) (.fork (.tip (readKept 164 1 [])) (.tip (readKept 439 1
  [0xfc09e2a080814a020813c541010110002])))) (.fork (.fork (.tip (readKept 92 1 [])) (.tip (readKept
  379 1 [0x20813c381010218001]))) (.fork (.tip (readKept 208 1 [])) (.tip (readKept 485 1 [])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 71 1
  [0x8204000fa020810003a807e04e9b040407201040800150004])) (.tip (readKept 623 1 []))) (.tip
  (readKept 319 1 [0x20813c741010060001]))) (.fork (.tip (readKept 189 1 [0x20813c741010214001]))
  (.tip (readKept 461 1 [])))) (.fork (.fork (.tip (readKept 116 1
  [0xfc09e2a080811c020813c54101013c002])) (.tip (readKept 412 1 []))) (.fork (.tip (readKept 228 1
  [])) (.tip (readKept 503 1 [0x1f813c741010208001]))))))))))

/-- The pivots of step 15. -/
noncomputable def step15Pivots : Store Pivot :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 369 371 1 1 [] [])) (.tip (readPivot 408 470 1 (-1) []
  [0x8204d8e040425000fc08e000808248020813a381010404003]))) (.tip (readPivot 450 588 1 1 []
  [0xe0304080092c001]))) (.fork (.fork (.tip (readPivot 151 153 1 (-1) [] [])) (.tip (readPivot 99
  101 1 (-1) []
  [0x20811c00101064003f027400202088007e04a8e040407700fc09b2a08080cc01f813a5410100d0005]))) (.tip
  (readPivot 226 103 1 1 [] [0x3040800198001])))) (.fork (.fork (.fork (.tip (readPivot 26 39 1 (-1)
  [] [0x2fc0800098001])) (.tip (readPivot 490 531 1 1 [0x20812a0010101f0001]
  [0x20021200fc0953a00181051403f0238a8006040aa010409d2a0018102800410274d822a0010201dc005, 0xbf])))
  (.tip (readPivot 34 63 1 (-1) [] [0x2fc08000f8001]))) (.fork (.tip (readPivot 330 332 1 (-1) []
  [])) (.tip (readPivot 605 608 1 1 [] [0x1d0304080097c001]))))) (.fork (.fork (.fork (.fork (.tip
  (readPivot 4 16 1 1 [] [0x304080003c001])) (.tip (readPivot 482 518 1 1 [] [0x1d03040800814001])))
  (.tip (readPivot 251 253 1 1 [] [0x10408e00080821602081363810103f8002]))) (.fork (.tip (readPivot
  452 542 1 1 [] [0x1b03040800874001])) (.tip (readPivot 338 341 1 (-1) [] [0x1d02fc0800550001]))))
  (.fork (.fork (.fork (.tip (readPivot 320 322 1 (-1) [] [])) (.tip (readPivot 400 402 1 1 []
  [0x410274a82020d3807e04d95040419300fc08e000808252020811c0010101fc004]))) (.tip (readPivot 403 405
  1 (-1) [] [0x7e04e9b040424b010409b1c080843a01f811c001010218003]))) (.fork (.tip (readPivot 610 613
  1 1 [] [0x1d03040800990001])) (.tip (readPivot 523 526 1 1 [] [0x1d03040800834001])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readPivot 212 370 1 (-1) [] [0x1d02fc08005c4001])) (.tip
  (readPivot 561 563 1 (-1) [] [0x8204d95040423e010409d2a0808472020813a0010104c4003]))) (.tip
  (readPivot 607 609 1 (-1) [] []))) (.fork (.fork (.tip (readPivot 267 269 1 (-1) [] [])) (.tip
  (readPivot 530 620 1 (-1) []
  [0xaa020812a38101091803f02380020211b008204e95040421a010409d36080842a01f812a001010564006,
  0x10409d2a08084]))) (.tip (readPivot 272 274 1 1 [] [0x1f812a381010528001])))) (.fork (.fork
  (.fork (.tip (readPivot 93 316 1 (-1) [] [0xe02fc08004ec001])) (.tip (readPivot 282 284 1 (-1) []
  [0x1f812a0010108b003f0254702020aa008204d950404124010409d36080823e020813a001010440005]))) (.tip
  (readPivot 280 283 1 1 [] [0x1d03040800468001]))) (.fork (.tip (readPivot 426 252 1 (-1) []
  [0x1d02fc08003ec001])) (.tip (readPivot 180 50 1 1 [] [0x30408000c4001]))))) (.fork (.fork (.fork
  (.fork (.tip (readPivot 464 578 1 1 [] [0x1b03040800904001])) (.tip (readPivot 83 298 1 (-1) []
  [0xe02fc08004a4001]))) (.tip (readPivot 343 346 1 1 [] [0x1d03040800564001]))) (.fork (.tip
  (readPivot 44 47 1 (-1) [] [0x1d02fc08000b8001])) (.tip (readPivot 546 548 1 (-1) []
  [0x10408e0008084a001f8136001010490002])))) (.fork (.fork (.fork (.tip (readPivot 541 543 1 1 []
  [0x1f811c001010904001])) (.tip (readPivot 556 558 1 1 []
  [0x4102380020212f807e04e9b040423600fc09d2a080846201f812a0010104a4004]))) (.tip (readPivot 122 124
  1 (-1) [] [0x7e04d80040421d00fc09d00080829e0208136381010218003]))) (.fork (.tip (readPivot 206 367
  1 (-1) [0x1f813a381010050001] [0x1d02fc08005b8001])) (.tip (readPivot 62 194 1 1 []
  [0x3f0274002020a2807e04a8e04040aa010409d2a0808140020813a6c10101dc004]))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.tip (readPivot 2 13 1 1 [] [0x3040800030001])) (.tip (readPivot 551 553 1 1
  [] [0x10408e0008084aa0208136001010454002]))) (.tip (readPivot 574 576 1 1 []
  [0x10408e0008084c8020813a6c101090403f026ca823a0010204ec003]))) (.fork (.fork (.tip (readPivot 244
  123 1 1 [] [0x30408001e8001])) (.tip (readPivot 423 425 1 (-1) []
  [0x8204e8e040425a00fc09b2a080849601f013a5410e00081026c01f811c0010104c4004]))) (.tip (readPivot 236
  174 1 1 [] [0x30408002b4001])))) (.fork (.fork (.fork (.tip (readPivot 587 589 1 1 [] [])) (.tip
  (readPivot 85 303 1 (-1) [0x1040800188001] [0x380bf020012e1c05f80030410002b4002]))) (.tip
  (readPivot 270 273 1 (-1) [] [0x1d02fc0800440001]))) (.fork (.tip (readPivot 353 356 1 1 []
  [0x1d0304080058c001])) (.tip (readPivot 41 75 1 (-1) [] [0xfc09d000808216020812a3810100f8002])))))
  (.fork (.fork (.fork (.fork (.tip (readPivot 246 249 1 1 [] [0x1d030408003e0001])) (.tip
  (readPivot 600 603 1 (-1) [] [0x1d02fc0800968001]))) (.tip (readPivot 262 264 1 1 []
  [0x7e04a80040422200fc0951c080828001f813a6c101042c003]))) (.fork (.tip (readPivot 6 19 1 1 []
  [0x3040800048001])) (.tip (readPivot 444 404 1 1 [] [0xe0304080064c001])))) (.fork (.fork (.fork
  (.tip (readPivot 350 352 1 1 [] [])) (.tip (readPivot 517 519 1 (-1) []
  [0x1f811c00101089c03f0274a8202109008204e8e04041a200fc09500080828a0208136381010404005]))) (.tip
  (readPivot 538 540 1 (-1) [] [0x8204e8e040424b00fc09d36080843a01f813600101053c003]))) (.fork (.tip
  (readPivot 28 42 1 (-1) [] [0x2fc08000a4001])) (.tip (readPivot 46 48 1 1 []
  [0x3f026c00202111008204700040419800fc09d36080806201f813a381010054004])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readPivot 355 357 1 (-1) [] [0x1f813a5410105c4001])) (.tip (readPivot 397 399
  1 (-1) [] [0x1f811c00101047c001]))) (.tip (readPivot 18 20 1 1 []
  [0x8204e8004040fe01040951c080813a01f8136541010054003]))) (.fork (.fork (.tip (readPivot 323 326 1
  (-1) [] [0x1d02fc0800514001])) (.tip (readPivot 52 54 1 1 []
  [0x4102740020211880820470004041a700fc09b2a080815a01f813a5410101fc004]))) (.tip (readPivot 287 289
  1 1 [] [0x1f812a381010564001])))) (.fork (.fork (.fork (.tip (readPivot 257 259 1 1 [] [])) (.tip
  (readPivot 386 414 1 1 [] [0xe03040800674001]))) (.tip (readPivot 340 342 1 1 []
  [0x7e04d95040416800fc09d3608082b201f813a001010528003]))) (.fork (.tip (readPivot 510 513 1 (-1) []
  [0x1d02fc0800800001])) (.tip (readPivot 302 304 1 (-1) []
  [0x3f02740020211f007e04e8e040416b010409b2a080826201f813a6c1010218004]))))) (.fork (.fork (.fork
  (.fork (.tip (readPivot 12 14 1 1 [] [0x8204d8004040f801040951c080812e01f813a6c101003c003])) (.tip
  (readPivot 297 299 1 (-1) [0xfc080013c001]
  [0x3f02540020211c808204a8e040415e00fc09d2a08082620208136541010218004]))) (.tip (readPivot 590 593
  1 (-1) [] [0x1d02fc0800940001]))) (.fork (.tip (readPivot 265 268 1 1 [] [0x1d0304080042c001]))
  (.tip (readPivot 572 575 1 (-1) [] [0x1d02fc08008f8001])))) (.fork (.fork (.fork (.tip (readPivot
  15 17 1 (-1) [] [])) (.tip (readPivot 488 521 1 1 [] [0x1d03040800820001]))) (.tip (readPivot 170
  214 1 (-1) [] [0x1f811c001010918001]))) (.fork (.tip (readPivot 430 255 1 (-1) []
  [0x1d02fc08003f8001])) (.tip (readPivot 165 115 1 (-1) []
  [0x8204a80040422c010409d360808154020813a5410100d0003])))))))) (.fork (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readPivot 577 579 1 (-1) [] [])) (.tip (readPivot 536 539 1 1 []
  [0x1d03040800868001]))) (.tip (readPivot 544 547 1 1 [] [0x1d03040800888001]))) (.fork (.fork
  (.tip (readPivot 204 364 1 (-1) [] [0x1d02fc08005ac001])) (.tip (readPivot 418 585 1 (-1) []
  [0xaa020813a54101091804102747020210d007e04d9504041a7010409d36080832601f811c0010104b8006,
  0x10409d1c08084]))) (.tip (readPivot 234 171 1 1 [] [0x30408002a8001])))) (.fork (.fork (.fork
  (.tip (readPivot 335 337 1 1 [] [])) (.tip (readPivot 549 552 1 (-1) [] [0x1d02fc080089c001])))
  (.tip (readPivot 160 162 1 1 [] [0x1f813a6c10101e8001]))) (.fork (.tip (readPivot 345 347 1 (-1)
  [] [0x1f813a5410105ac001])) (.tip (readPivot 38 40 1 (-1) []
  [0x1401f813600101041804102547020201c808204d95040402e010409d36080805201f813a381010048006,
  0x10408e0008083]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 141 152 1 (-1) []
  [0x2fc080025c001])) (.tip (readPivot 508 567 1 1 [0x1f812a001010178001]
  [0x8204a8e000c0848c000bf020023600fc09d2a0018102b403f0274d822a0010201fc004]))) (.tip (readPivot 254
  256 1 (-1) [] [0x208136541010404001]))) (.fork (.tip (readPivot 582 622 1 1 [] [])) (.tip
  (readPivot 413 472 1 (-1) [] [0x1f813a6c1010918001])))) (.fork (.fork (.fork (.tip (readPivot 325
  327 1 1 [] [])) (.tip (readPivot 474 534 1 (-1) [0xfc08001c0001]
  [0x740bf36060820012f9b02fc0800854002]))) (.tip (readPivot 406 409 1 1 [] [0x1d03040800660001])))
  (.fork (.tip (readPivot 21 23 1 (-1) [] [])) (.tip (readPivot 566 568 1 (-1) []
  [0x8204700040426900fc09d2a080847c01f813a6c10108e4003])))))) (.fork (.fork (.fork (.fork (.fork
  (.tip (readPivot 315 317 1 (-1) [] [0x1f813a3810105c4001])) (.tip (readPivot 157 159 1 (-1) []
  [0x8204d9504040a0010409d2a08080ee020813a3810100d0003]))) (.tip (readPivot 615 618 1 (-1) []
  [0x1d02fc08009a4001]))) (.fork (.fork (.tip (readPivot 318 321 1 1 [] [0x1d03040800500001])) (.tip
  (readPivot 533 535 1 (-1) []
  [0x3f0274a820212d007e047000404239010409b2a080843a020812a001010578004]))) (.tip (readPivot 275 278
  1 1 [] [0x1d03040800454001])))) (.fork (.fork (.fork (.tip (readPivot 134 136 1 1 []
  [0x1f8136001010904001])) (.tip (readPivot 292 130 1 (-1) []
  [0x3f026c702020b4007e04e9b040412e00fc09b2a0808252020813a001010454004]))) (.tip (readPivot 285 288
  1 (-1) [] [0x1d02fc080047c001]))) (.fork (.tip (readPivot 458 135 1 (-1) [] [0x2fc0800218001]))
  (.tip (readPivot 224 100 1 1 [] [0x304080018c001]))))) (.fork (.fork (.fork (.fork (.tip
  (readPivot 569 571 1 1 [] [0x1f8136541010904001])) (.tip (readPivot 173 175 1 (-1) []
  [0x7e04700040424b010409d00080847c020813a6c1010218003]))) (.tip (readPivot 448 583 1 1 []
  [0xe03040800918001]))) (.fork (.tip (readPivot 143 155 1 (-1) [] [0x2fc0800268001])) (.tip
  (readPivot 554 557 1 (-1) [] [0x1d02fc08008b0001])))) (.fork (.fork (.fork (.tip (readPivot 8 22 1
  1 [] [0x3040800054001])) (.tip (readPivot 91 311 1 (-1) [] [0xe02fc08004d8001]))) (.tip (readPivot
  154 156 1 1 [] [0x8204d95040409d00fc09d2a080807c01f8136381010054003]))) (.fork (.tip (readPivot
  333 336 1 (-1) [] [0x1d02fc080053c001])) (.tip (readPivot 163 166 1 1 []
  [0x1d03040800294001]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 366 368 1
  (-1) [] [])) (.tip (readPivot 559 562 1 1 [] [0x1d030408008c4001]))) (.tip (readPivot 602 604 1 1
  [] [0x41026ca8202132007e04e80040416e00f80953a00181058c003]))) (.fork (.fork (.tip (readPivot 248
  250 1 (-1) [] [0x20811c001010418001])) (.tip (readPivot 525 527 1 (-1) []
  [0xa001f811c0010108b00410274d8202109008204e95040420801040951c080833a01f812a001010550006,
  0x10409b2a08084]))) (.tip (readPivot 242 120 1 1 [] [0x30408001dc001])))) (.fork (.fork (.fork
  (.tip (readPivot 617 619 1 1 [] [])) (.tip (readPivot 102 104 1 1 []
  [0x3f0238002020c9808204e800404115010409d36080815a01f81363810101e8004]))) (.tip (readPivot 277 279
  1 (-1) [] [0xfc09b1c080829e01f813a001010218002]))) (.fork (.tip (readPivot 392 395 1 (-1) []
  [0x1d02fc0800628001])) (.tip (readPivot 125 128 1 (-1) [] [0x1b02fc08001fc001]))))) (.fork (.fork
  (.fork (.fork (.tip (readPivot 363 365 1 1 [] [])) (.tip (readPivot 310 137 1 (-1) []
  [0xfc0951c08082c6020813a5410104ec002]))) (.tip (readPivot 328 331 1 1 [] [0x1d03040800528001])))
  (.fork (.tip (readPivot 32 58 1 (-1) [] [0x2fc08000e4001])) (.tip (readPivot 512 514 1 1 []
  [0x7e047000404222010409b1c080833001f812a001010500003])))) (.fork (.fork (.fork (.tip (readPivot
  360 362 1 (-1) [] [])) (.tip (readPivot 520 522 1 1 []
  [0x1f811c0010108c403f026ca820210d007e04e95040421500fc09d1c080834e01f812a001010528005]))) (.tip
  (readPivot 597 599 1 (-1) [] [0x7e04e95040426900fc09d0008082d6020813600101053c003]))) (.fork (.tip
  (readPivot 145 158 1 (-1) [] [0x2fc0800274001])) (.tip (readPivot 57 59 1 1 []
  [0x3f025400202106807e04d800404140010409d2a080813a01f813a6c10100f8004])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readPivot 612 614 1 (-1) [] [0x3f026ca823a0010205c4001])) (.tip (readPivot
  432 401 1 (-1) [] [0xe02fc0800640001]))) (.tip (readPivot 147 161 1 (-1) [] [0x2fc0800280001])))
  (.fork (.fork (.tip (readPivot 358 361 1 1 [] [0x1d030408005a0001])) (.tip (readPivot 119 121 1 1
  [] [0x4102540020210a808204e80040414a01040951c08080fe02081365410101e8004]))) (.tip (readPivot 290
  293 1 (-1) [] [0x1d02fc0800490001])))) (.fork (.fork (.fork (.tip (readPivot 260 263 1 (-1) []
  [0x1d02fc0800418001])) (.tip (readPivot 390 424 1 1 [] [0xe0304080069c001]))) (.tip (readPivot 394
  468 1 (-1) [] [0xfc08e000808234020813a3810103f8002]))) (.fork (.tip (readPivot 592 594 1 1 []
  [0x1f81360010105a0001])) (.tip (readPivot 466 398 1 1 [0x20813a6c101015c001]
  [0x7e04d9d2a0c083306c0bf020018d00fc09d3608700040811a010409d363818103f8004]))))) (.fork (.fork
  (.fork (.fork (.tip (readPivot 476 570 1 1 [] [0x1b030408008e4001])) (.tip (readPivot 416 419 1
  (-1) [0x20813a6c1010200001]
  [0x8204d9d1c0c084a06c0c102001a200fc09d36087000408124010409d36381810404004]))) (.tip (readPivot 127
  132 1 (-1) [] [0x10409500080847201f8136541010218002]))) (.fork (.tip (readPivot 305 307 1 1 []
  [0xe817e6c0c12a05f8002fc20004ec001])) (.tip (readPivot 595 598 1 1 [] [0x1d03040800954001]))))
  (.fork (.fork (.fork (.tip (readPivot 87 306 1 (-1) [] [0xe02fc08004c4001])) (.tip (readPivot 49
  51 1 (-1) []
  [0x4e020811c0010106880410274a8202055007e04e8e04040a0010409d3608080cc02081365410100d0006,
  0xfc09d0008084]))) (.tip (readPivot 182 53 1 1 [] [0x30408000d0001]))) (.fork (.tip (readPivot 442
  258 1 (-1) [] [0x1d02fc0800404001])) (.tip (readPivot 348 351 1 (-1) []
  [0x1d02fc0800578001])))))))))

/-- The step that scans crossing 15. -/
noncomputable def step15 : Step where
  points := [9, 31]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1d3e7c484])) (.tip ([0x1d3e7c484]))) (.tip ([0x1d3e7c484]))) (.fork (.tip
    ([0x3e7c484])) (.tip ([0xe3e7c484])))) (.fork (.fork (.tip ([0xe3e7c484])) (.tip
    ([0x1d3e7c484]))) (.fork (.tip ([0x1d3e7c484])) (.tip ([0x153e7c484]))))) (.fork (.fork (.fork
    (.tip ([0x1d3e7c484])) (.tip ([0x1f3e7c484]))) (.fork (.tip ([0x1d3e7c484])) (.tip
    ([0x1b3e7c484])))) (.fork (.fork (.tip ([0x1d3e7c484])) (.tip ([0x1f3e7c484]))) (.fork (.tip
    ([0x1f3e7c484])) (.tip ([0x1d3e7c484])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1f3e7c484])) (.tip ([0x1d3e7c484]))) (.tip ([0x1f3e7c484]))) (.fork (.tip ([0x1f3e7c484]))
    (.tip ([0x1b3e7c484])))) (.fork (.fork (.tip ([0xe3e7c484])) (.tip ([0xe3e7c484]))) (.fork (.tip
    ([0x1d3e7c484])) (.tip ([0x1d3e7c484]))))) (.fork (.fork (.fork (.tip ([0x1f3e7c484])) (.tip
    ([0x1f3e7c484]))) (.fork (.tip ([0x1d3e7c484])) (.tip ([0x1d3e7c484])))) (.fork (.fork (.tip
    ([0x1f3e7c484])) (.tip ([0x1b3e7c484]))) (.fork (.tip ([0x1d3e7c484])) (.tip
    ([0x1f3e7c484]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3e7c484])) (.tip
    ([0x1d3e7c484]))) (.tip ([0x1d3e7c484]))) (.fork (.tip ([0x1f3e7c484])) (.tip ([0x1b3e7c484]))))
    (.fork (.fork (.tip ([0xe3e7c484])) (.tip ([0x1d3e7c484]))) (.fork (.tip ([0x3e7c484])) (.tip
    ([0x1f3e7c484]))))) (.fork (.fork (.fork (.tip ([0x1f3e7c484])) (.tip ([0x1f3e7c484]))) (.fork
    (.tip ([0x1d3e7c484])) (.tip ([0x1d3e7c484])))) (.fork (.fork (.tip ([0x1b3e7c484])) (.tip
    ([0x1f3e7c484]))) (.fork (.tip ([0x1d3e7c484])) (.tip ([0x1d3e7c484])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3e7c484])) (.tip ([0x153e7c484]))) (.tip ([0x1f3e7c484]))) (.fork (.tip
    ([0x1d3e7c484])) (.tip ([0x1b3e7c484])))) (.fork (.fork (.tip ([0x1f3e7c484])) (.tip
    ([0x1f3e7c484]))) (.fork (.tip ([0x1b3e7c484])) (.tip ([0x1f3e7c484]))))) (.fork (.fork (.fork
    (.tip ([0x1b3e7c484])) (.tip ([0x1f3e7c484]))) (.fork (.tip ([0x1d3e7c484])) (.tip
    ([0x1b3e7c484])))) (.fork (.fork (.tip ([0x153e7c484])) (.tip ([0x1d3e7c484]))) (.fork (.tip
    ([0x1d3e7c484])) (.tip ([0x1d3e7c484])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x3e7c484])) (.tip ([0x1d3e7c484]))) (.tip ([0x1d3e7c484]))) (.fork (.tip
    ([0x1d3e7c484])) (.tip ([0xe3e7c484])))) (.fork (.fork (.tip ([0xe3e7c484])) (.tip
    ([0x1d3e7c484]))) (.fork (.tip ([0x1d3e7c484])) (.tip ([0x1f3e7c484]))))) (.fork (.fork (.fork
    (.tip ([0x1f3e7c484])) (.tip ([0x1f3e7c484]))) (.fork (.tip ([0x1d3e7c484])) (.tip
    ([0x1b3e7c484])))) (.fork (.fork (.tip ([0x1d3e7c484])) (.tip ([0x1f3e7c484]))) (.fork (.tip
    ([0x1f3e7c484])) (.tip ([0x1d3e7c484])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1d3e7c484])) (.tip ([0x1d3e7c484]))) (.tip ([0x1f3e7c484]))) (.fork (.tip ([0x1f3e7c484]))
    (.tip ([0x1b3e7c484])))) (.fork (.fork (.tip ([0x1d3e7c484])) (.tip ([0x1d3e7c484]))) (.fork
    (.tip ([0x3e7c484])) (.tip ([0x1f3e7c484]))))) (.fork (.fork (.fork (.tip ([0x1f3e7c484])) (.tip
    ([0x1f3e7c484]))) (.fork (.tip ([0x1d3e7c484])) (.tip ([0x153e7c484])))) (.fork (.fork (.tip
    ([0x153e7c484])) (.tip ([0xe3e7c484]))) (.fork (.tip ([0x1d3e7c484])) (.tip
    ([0x1f3e7c484]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1f3e7c484])) (.tip
    ([0x1d3e7c484]))) (.tip ([0x1f3e7c484]))) (.fork (.tip ([0x1f3e7c484])) (.tip ([0x3e7c484]))))
    (.fork (.fork (.tip ([0xe3e7c484])) (.tip ([0x1d3e7c484]))) (.fork (.tip ([0x1d3e7c484])) (.tip
    ([0x1d3e7c484]))))) (.fork (.fork (.fork (.tip ([0x1f3e7c484])) (.tip ([0x1f3e7c484]))) (.fork
    (.tip ([0x1d3e7c484])) (.tip ([0x1d3e7c484])))) (.fork (.fork (.tip ([0x1f3e7c484])) (.tip
    ([0x1f3e7c484]))) (.fork (.tip ([0x1d3e7c484])) (.tip ([0x1d3e7c484])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3e7c484])) (.tip ([0x1f3e7c484]))) (.fork (.tip ([0x3e7c484])) (.tip
    ([0x153e7c484])))) (.fork (.fork (.tip ([0x1d3e7c484])) (.tip ([0x1f3e7c484]))) (.fork (.tip
    ([0x3e7c484])) (.tip ([0x1d3e7c484]))))) (.fork (.fork (.fork (.tip ([0xe3e7c484])) (.tip
    ([0x1f3e7c484]))) (.fork (.tip ([0x1d3e7c484])) (.tip ([0x1d3e7c484])))) (.fork (.fork (.tip
    ([0x3e7c484])) (.tip ([0x1d3e7c484]))) (.fork (.tip ([0x1d3e7c484])) (.tip
    ([0x1d3e7c484]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3e7c484])) (.tip ([0x1f3e7c484]))) (.tip ([0x1f3e7c484]))) (.fork (.tip ([0x3e7c484])) (.tip
    ([0x1d3e7c484])))) (.fork (.fork (.tip ([0x1d3e7c484])) (.tip ([0xe3e7c484]))) (.fork (.tip
    ([0x1b3e7c484])) (.tip ([0x1d3e7c484]))))) (.fork (.fork (.fork (.tip ([0x1f3e7c484])) (.tip
    ([0x1d3e7c484]))) (.fork (.tip ([0x1b3e7c484])) (.tip ([0x1d3e7c484])))) (.fork (.fork (.tip
    ([0x1d3e7c484])) (.tip ([0x1d3e7c484]))) (.fork (.tip ([0x1f3e7c484])) (.tip
    ([0x1f3e7c484])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1f3e7c484])) (.tip
    ([0x1f3e7c484]))) (.tip ([0x1d3e7c484]))) (.fork (.tip ([0x1d3e7c484])) (.tip ([0x153e7c484]))))
    (.fork (.fork (.tip ([0xe3e7c484])) (.tip ([0xe3e7c484]))) (.fork (.tip ([0x3e7c484])) (.tip
    ([0x1f3e7c484]))))) (.fork (.fork (.fork (.tip ([0x1d3e7c484])) (.tip ([0x1d3e7c484]))) (.fork
    (.tip ([0x153e7c484])) (.tip ([0x1b3e7c484])))) (.fork (.fork (.tip ([0x1b3e7c484])) (.tip
    ([0x1d3e7c484]))) (.fork (.tip ([0x1f3e7c484])) (.tip ([0x1d3e7c484]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x1d3e7c484])) (.tip ([0x1f3e7c484]))) (.tip ([0x1f3e7c484])))
    (.fork (.tip ([0x1f3e7c484])) (.tip ([0x1b3e7c484])))) (.fork (.fork (.tip ([0xe3e7c484])) (.tip
    ([0xe3e7c484]))) (.fork (.tip ([0x3e7c484])) (.tip ([0x1f3e7c484]))))) (.fork (.fork (.fork
    (.tip ([0x1f3e7c484])) (.tip ([0x1d3e7c484]))) (.fork (.tip ([0x153e7c484])) (.tip
    ([0x153e7c484])))) (.fork (.fork (.tip ([0x1f3e7c484])) (.tip ([0x1d3e7c484]))) (.fork (.tip
    ([0x1f3e7c484])) (.tip ([0x1f3e7c484])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1d3e7c484])) (.tip ([0x153e7c484]))) (.tip ([0x1d3e7c484]))) (.fork (.tip ([0x3e7c484]))
    (.tip ([0x1b3e7c484])))) (.fork (.fork (.tip ([0x1f3e7c484])) (.tip ([0x1f3e7c484]))) (.fork
    (.tip ([0x3e7c484])) (.tip ([0x1f3e7c484]))))) (.fork (.fork (.fork (.tip ([0x1d3e7c484])) (.tip
    ([0x1f3e7c484]))) (.fork (.tip ([0x153e7c484])) (.tip ([0x1d3e7c484])))) (.fork (.fork (.tip
    ([0x1d3e7c484])) (.tip ([0x153e7c484]))) (.fork (.tip ([0x1f3e7c484])) (.tip
    ([0x1f3e7c484])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3e7c484]))
    (.tip ([0x1f3e7c484]))) (.tip ([0x1f3e7c484]))) (.fork (.tip ([0x1f3e7c484])) (.tip
    ([0xe3e7c484])))) (.fork (.fork (.tip ([0x1d3e7c484])) (.tip ([0xe3e7c484]))) (.fork (.tip
    ([0x1b3e7c484])) (.tip ([0x1d3e7c484]))))) (.fork (.fork (.fork (.tip ([0x1d3e7c484])) (.tip
    ([0x1d3e7c484]))) (.fork (.tip ([0x153e7c484])) (.tip ([0x1d3e7c484])))) (.fork (.fork (.tip
    ([0x153e7c484])) (.tip ([0x1d3e7c484]))) (.fork (.tip ([0x1f3e7c484])) (.tip
    ([0x1f3e7c484])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3e7c484])) (.tip
    ([0x1f3e7c484]))) (.tip ([0x1d3e7c484]))) (.fork (.tip ([0x1f3e7c484])) (.tip ([0x1d3e7c484]))))
    (.fork (.fork (.tip ([0x1b3e7c484])) (.tip ([0x1f3e7c484]))) (.fork (.tip ([0x1d3e7c484])) (.tip
    ([0x1d3e7c484]))))) (.fork (.fork (.fork (.tip ([0x1d3e7c484])) (.tip ([0x1d3e7c484]))) (.fork
    (.tip ([0x1d3e7c484])) (.tip ([0x1d3e7c484])))) (.fork (.fork (.tip ([0x1f3e7c484])) (.tip
    ([0x1b3e7c484]))) (.fork (.tip ([0x1f3e7c484])) (.tip ([0x1f3e7c484]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x1f3e7c484])) (.tip ([0x1f3e7c484]))) (.tip ([0x1d3e7c484])))
    (.fork (.tip ([0x1d3e7c484])) (.tip ([0x3e7c484])))) (.fork (.fork (.tip ([0x1d3e7c484])) (.tip
    ([0xe3e7c484]))) (.fork (.tip ([0x3e7c484])) (.tip ([0x1f3e7c484]))))) (.fork (.fork (.fork
    (.tip ([0x1d3e7c484])) (.tip ([0x1d3e7c484]))) (.fork (.tip ([0x1b3e7c484])) (.tip
    ([0x153e7c484])))) (.fork (.fork (.tip ([0x1b3e7c484])) (.tip ([0x1d3e7c484]))) (.fork (.tip
    ([0x1f3e7c484])) (.tip ([0x1f3e7c484])))))) (.fork (.fork (.fork (.fork (.tip ([0x3e7c484]))
    (.tip ([0x1d3e7c484]))) (.fork (.tip ([0x3e7c484])) (.tip ([0x1b3e7c484])))) (.fork (.fork (.tip
    ([0x1b3e7c484])) (.tip ([0x1d3e7c484]))) (.fork (.tip ([0x1d3e7c484])) (.tip ([0x1f3e7c484])))))
    (.fork (.fork (.fork (.tip ([0x1d3e7c484])) (.tip ([0x1f3e7c484]))) (.fork (.tip
    ([0x153e7c484])) (.tip ([0x153e7c484])))) (.fork (.fork (.tip ([0x3e7c484])) (.tip
    ([0x1d3e7c484]))) (.fork (.tip ([0x1f3e7c484])) (.tip ([0x1f3e7c484])))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d3e78484])) (.tip ([0x1d3e78484])))
    (.tip ([0x1d3e78484]))) (.fork (.tip ([0x3e78484])) (.tip ([0xe3e78484])))) (.fork (.fork (.tip
    ([0xe3e78484])) (.tip ([0x1d3e78484]))) (.fork (.tip ([0x1d3e78484])) (.tip ([0x153e78484])))))
    (.fork (.fork (.fork (.tip ([0x1d3e78484])) (.tip ([0x1e3e78484]))) (.fork (.tip
    ([0x1d3e78484])) (.tip ([0x1b3e78484])))) (.fork (.fork (.tip ([0x1d3e78484])) (.tip
    ([0x1e3e78484]))) (.fork (.tip ([0x1e3e78484])) (.tip ([0x1d3e78484])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1e3e78484])) (.tip ([0x1d3e78484]))) (.tip ([0x1e3e78484]))) (.fork
    (.tip ([0x1e3e78484])) (.tip ([0x1b3e78484])))) (.fork (.fork (.tip ([0xe3e78484])) (.tip
    ([0xe3e78484]))) (.fork (.tip ([0x1d3e78484])) (.tip ([0x1d3e78484]))))) (.fork (.fork (.fork
    (.tip ([0x1e3e78484])) (.tip ([0x1e3e78484]))) (.fork (.tip ([0x1d3e78484])) (.tip
    ([0x1d3e78484])))) (.fork (.fork (.tip ([0x1e3e78484])) (.tip ([0x1b3e78484]))) (.fork (.tip
    ([0x1d3e78484])) (.tip ([0x1e3e78484]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3e78484])) (.tip ([0x1d3e78484]))) (.tip ([0x1d3e78484]))) (.fork (.tip ([0x1e3e78484]))
    (.tip ([0x1b3e78484])))) (.fork (.fork (.tip ([0xe3e78484])) (.tip ([0x1d3e78484]))) (.fork
    (.tip ([0x3e78484])) (.tip ([0x1e3e78484]))))) (.fork (.fork (.fork (.tip ([0x1e3e78484])) (.tip
    ([0x1e3e78484]))) (.fork (.tip ([0x1d3e78484])) (.tip ([0x1d3e78484])))) (.fork (.fork (.tip
    ([0x1b3e78484])) (.tip ([0x1e3e78484]))) (.fork (.tip ([0x1d3e78484])) (.tip
    ([0x1d3e78484])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3e78484])) (.tip
    ([0x153e78484]))) (.tip ([0x1e3e78484]))) (.fork (.tip ([0x1d3e78484])) (.tip ([0x1b3e78484]))))
    (.fork (.fork (.tip ([0x1e3e78484])) (.tip ([0x1e3e78484]))) (.fork (.tip ([0x1b3e78484])) (.tip
    ([0x1e3e78484]))))) (.fork (.fork (.fork (.tip ([0x1b3e78484])) (.tip ([0x1e3e78484]))) (.fork
    (.tip ([0x1d3e78484])) (.tip ([0x1b3e78484])))) (.fork (.fork (.tip ([0x153e78484])) (.tip
    ([0x1d3e78484]))) (.fork (.tip ([0x1d3e78484])) (.tip ([0x1d3e78484])))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x3e78484])) (.tip ([0x1d3e78484]))) (.tip
    ([0x1d3e78484]))) (.fork (.tip ([0x1d3e78484])) (.tip ([0xe3e78484])))) (.fork (.fork (.tip
    ([0xe3e78484])) (.tip ([0x1d3e78484]))) (.fork (.tip ([0x1d3e78484])) (.tip ([0x1e3e78484])))))
    (.fork (.fork (.fork (.tip ([0x1e3e78484])) (.tip ([0x1e3e78484]))) (.fork (.tip
    ([0x1d3e78484])) (.tip ([0x1b3e78484])))) (.fork (.fork (.tip ([0x1d3e78484])) (.tip
    ([0x1e3e78484]))) (.fork (.tip ([0x1e3e78484])) (.tip ([0x1d3e78484])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1d3e78484])) (.tip ([0x1d3e78484]))) (.tip ([0x1e3e78484]))) (.fork
    (.tip ([0x1e3e78484])) (.tip ([0x1b3e78484])))) (.fork (.fork (.tip ([0x1d3e78484])) (.tip
    ([0x1d3e78484]))) (.fork (.tip ([0x3e78484])) (.tip ([0x1e3e78484]))))) (.fork (.fork (.fork
    (.tip ([0x1e3e78484])) (.tip ([0x1e3e78484]))) (.fork (.tip ([0x1d3e78484])) (.tip
    ([0x153e78484])))) (.fork (.fork (.tip ([0x153e78484])) (.tip ([0xe3e78484]))) (.fork (.tip
    ([0x1d3e78484])) (.tip ([0x1e3e78484]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1e3e78484])) (.tip ([0x1d3e78484]))) (.tip ([0x1e3e78484]))) (.fork (.tip ([0x1e3e78484]))
    (.tip ([0x3e78484])))) (.fork (.fork (.tip ([0xe3e78484])) (.tip ([0x1d3e78484]))) (.fork (.tip
    ([0x1d3e78484])) (.tip ([0x1d3e78484]))))) (.fork (.fork (.fork (.tip ([0x1e3e78484])) (.tip
    ([0x1e3e78484]))) (.fork (.tip ([0x1d3e78484])) (.tip ([0x1d3e78484])))) (.fork (.fork (.tip
    ([0x1e3e78484])) (.tip ([0x1e3e78484]))) (.fork (.tip ([0x1d3e78484])) (.tip
    ([0x1d3e78484])))))) (.fork (.fork (.fork (.fork (.tip ([0x3e78484])) (.tip ([0x1e3e78484])))
    (.fork (.tip ([0x3e78484])) (.tip ([0x153e78484])))) (.fork (.fork (.tip ([0x1d3e78484])) (.tip
    ([0x1e3e78484]))) (.fork (.tip ([0x3e78484])) (.tip ([0x1d3e78484]))))) (.fork (.fork (.fork
    (.tip ([0xe3e78484])) (.tip ([0x1e3e78484]))) (.fork (.tip ([0x1d3e78484])) (.tip
    ([0x1d3e78484])))) (.fork (.fork (.tip ([0x3e78484])) (.tip ([0x1d3e78484]))) (.fork (.tip
    ([0x1d3e78484])) (.tip ([0x1d3e78484]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3e78484])) (.tip ([0x1e3e78484]))) (.tip ([0x1e3e78484]))) (.fork (.tip
    ([0x3e78484])) (.tip ([0x1d3e78484])))) (.fork (.fork (.tip ([0x1d3e78484])) (.tip
    ([0xe3e78484]))) (.fork (.tip ([0x1b3e78484])) (.tip ([0x1d3e78484]))))) (.fork (.fork (.fork
    (.tip ([0x1e3e78484])) (.tip ([0x1d3e78484]))) (.fork (.tip ([0x1b3e78484])) (.tip
    ([0x1d3e78484])))) (.fork (.fork (.tip ([0x1d3e78484])) (.tip ([0x1d3e78484]))) (.fork (.tip
    ([0x1e3e78484])) (.tip ([0x1e3e78484])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1e3e78484])) (.tip ([0x1e3e78484]))) (.tip ([0x1d3e78484]))) (.fork (.tip ([0x1d3e78484]))
    (.tip ([0x153e78484])))) (.fork (.fork (.tip ([0xe3e78484])) (.tip ([0xe3e78484]))) (.fork (.tip
    ([0x3e78484])) (.tip ([0x1e3e78484]))))) (.fork (.fork (.fork (.tip ([0x1d3e78484])) (.tip
    ([0x1d3e78484]))) (.fork (.tip ([0x153e78484])) (.tip ([0x1b3e78484])))) (.fork (.fork (.tip
    ([0x1b3e78484])) (.tip ([0x1d3e78484]))) (.fork (.tip ([0x1e3e78484])) (.tip
    ([0x1d3e78484]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d3e78484])) (.tip
    ([0x1e3e78484]))) (.tip ([0x1e3e78484]))) (.fork (.tip ([0x1e3e78484])) (.tip ([0x1b3e78484]))))
    (.fork (.fork (.tip ([0xe3e78484])) (.tip ([0xe3e78484]))) (.fork (.tip ([0x3e78484])) (.tip
    ([0x1e3e78484]))))) (.fork (.fork (.fork (.tip ([0x1e3e78484])) (.tip ([0x1d3e78484]))) (.fork
    (.tip ([0x153e78484])) (.tip ([0x153e78484])))) (.fork (.fork (.tip ([0x1e3e78484])) (.tip
    ([0x1d3e78484]))) (.fork (.tip ([0x1e3e78484])) (.tip ([0x1e3e78484])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1d3e78484])) (.tip ([0x153e78484]))) (.tip ([0x1d3e78484]))) (.fork
    (.tip ([0x3e78484])) (.tip ([0x1b3e78484])))) (.fork (.fork (.tip ([0x1e3e78484])) (.tip
    ([0x1e3e78484]))) (.fork (.tip ([0x3e78484])) (.tip ([0x1e3e78484]))))) (.fork (.fork (.fork
    (.tip ([0x1d3e78484])) (.tip ([0x1e3e78484]))) (.fork (.tip ([0x153e78484])) (.tip
    ([0x1d3e78484])))) (.fork (.fork (.tip ([0x1d3e78484])) (.tip ([0x153e78484]))) (.fork (.tip
    ([0x1e3e78484])) (.tip ([0x1e3e78484])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x3e78484])) (.tip ([0x1e3e78484]))) (.tip ([0x1e3e78484]))) (.fork (.tip
    ([0x1e3e78484])) (.tip ([0xe3e78484])))) (.fork (.fork (.tip ([0x1d3e78484])) (.tip
    ([0xe3e78484]))) (.fork (.tip ([0x1b3e78484])) (.tip ([0x1d3e78484]))))) (.fork (.fork (.fork
    (.tip ([0x1d3e78484])) (.tip ([0x1d3e78484]))) (.fork (.tip ([0x153e78484])) (.tip
    ([0x1d3e78484])))) (.fork (.fork (.tip ([0x153e78484])) (.tip ([0x1d3e78484]))) (.fork (.tip
    ([0x1e3e78484])) (.tip ([0x1e3e78484])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3e78484])) (.tip ([0x1e3e78484]))) (.tip ([0x1d3e78484]))) (.fork (.tip ([0x1e3e78484]))
    (.tip ([0x1d3e78484])))) (.fork (.fork (.tip ([0x1b3e78484])) (.tip ([0x1e3e78484]))) (.fork
    (.tip ([0x1d3e78484])) (.tip ([0x1d3e78484]))))) (.fork (.fork (.fork (.tip ([0x1d3e78484]))
    (.tip ([0x1d3e78484]))) (.fork (.tip ([0x1d3e78484])) (.tip ([0x1d3e78484])))) (.fork (.fork
    (.tip ([0x1e3e78484])) (.tip ([0x1b3e78484]))) (.fork (.tip ([0x1e3e78484])) (.tip
    ([0x1e3e78484]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1e3e78484])) (.tip
    ([0x1e3e78484]))) (.tip ([0x1d3e78484]))) (.fork (.tip ([0x1d3e78484])) (.tip ([0x3e78484]))))
    (.fork (.fork (.tip ([0x1d3e78484])) (.tip ([0xe3e78484]))) (.fork (.tip ([0x3e78484])) (.tip
    ([0x1e3e78484]))))) (.fork (.fork (.fork (.tip ([0x1d3e78484])) (.tip ([0x1d3e78484]))) (.fork
    (.tip ([0x1b3e78484])) (.tip ([0x153e78484])))) (.fork (.fork (.tip ([0x1b3e78484])) (.tip
    ([0x1d3e78484]))) (.fork (.tip ([0x1e3e78484])) (.tip ([0x1e3e78484])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3e78484])) (.tip ([0x1d3e78484]))) (.fork (.tip ([0x3e78484])) (.tip
    ([0x1b3e78484])))) (.fork (.fork (.tip ([0x1b3e78484])) (.tip ([0x1d3e78484]))) (.fork (.tip
    ([0x1d3e78484])) (.tip ([0x1e3e78484]))))) (.fork (.fork (.fork (.tip ([0x1d3e78484])) (.tip
    ([0x1e3e78484]))) (.fork (.tip ([0x153e78484])) (.tip ([0x153e78484])))) (.fork (.fork (.tip
    ([0x3e78484])) (.tip ([0x1d3e78484]))) (.fork (.tip ([0x1e3e78484])) (.tip
    ([0x1e3e78484]))))))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    0) (.tip 590)) (.tip 290)) (.fork (.tip 145) (.tip 444))) (.fork (.fork (.tip 75) (.tip 372))
    (.fork (.tip 216) (.tip 508)))) (.fork (.fork (.fork (.tip 36) (.tip 330)) (.fork (.tip 184)
    (.tip 476))) (.fork (.fork (.tip 109) (.tip 408)) (.fork (.tip 248) (.tip 549))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 18) (.tip 610)) (.tip 310)) (.fork (.tip 165) (.tip 460))) (.fork
    (.fork (.tip 91) (.tip 388)) (.fork (.tip 232) (.tip 528)))) (.fork (.fork (.fork (.tip 57)
    (.tip 350)) (.fork (.tip 200) (.tip 492))) (.fork (.fork (.tip 127) (.tip 428)) (.fork (.tip
    270) (.tip 569)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 8) (.tip 600)) (.tip 300))
    (.fork (.tip 154) (.tip 452))) (.fork (.fork (.tip 83) (.tip 380)) (.fork (.tip 224) (.tip
    517)))) (.fork (.fork (.fork (.tip 46) (.tip 340)) (.fork (.tip 192) (.tip 484))) (.fork (.fork
    (.tip 117) (.tip 418)) (.fork (.tip 260) (.tip 559))))) (.fork (.fork (.fork (.fork (.fork (.tip
    28) (.tip 620)) (.tip 320)) (.fork (.tip 176) (.tip 468))) (.fork (.fork (.tip 99) (.tip 397))
    (.fork (.tip 240) (.tip 538)))) (.fork (.fork (.fork (.tip 67) (.tip 360)) (.fork (.tip 208)
    (.tip 500))) (.fork (.fork (.tip 137) (.tip 436)) (.fork (.tip 280) (.tip 580))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 4) (.tip 595)) (.tip 295)) (.fork (.tip 149)
    (.tip 448))) (.fork (.fork (.tip 79) (.tip 376)) (.fork (.tip 220) (.tip 512)))) (.fork (.fork
    (.fork (.tip 41) (.tip 335)) (.fork (.tip 188) (.tip 480))) (.fork (.fork (.tip 113) (.tip 413))
    (.fork (.tip 254) (.tip 554))))) (.fork (.fork (.fork (.fork (.fork (.tip 24) (.tip 615)) (.tip
    315)) (.fork (.tip 170) (.tip 464))) (.fork (.fork (.tip 95) (.tip 392)) (.fork (.tip 236) (.tip
    533)))) (.fork (.fork (.fork (.tip 62) (.tip 355)) (.fork (.tip 204) (.tip 496))) (.fork (.fork
    (.tip 132) (.tip 432)) (.fork (.tip 275) (.tip 574)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 12) (.tip 605)) (.tip 305)) (.fork (.tip 160) (.tip 456))) (.fork (.fork (.tip 87)
    (.tip 384)) (.fork (.tip 228) (.tip 523)))) (.fork (.fork (.fork (.tip 52) (.tip 345)) (.fork
    (.tip 196) (.tip 488))) (.fork (.fork (.tip 122) (.tip 423)) (.fork (.tip 265) (.tip 564)))))
    (.fork (.fork (.fork (.fork (.tip 32) (.tip 325)) (.fork (.tip 180) (.tip 472))) (.fork (.fork
    (.tip 105) (.tip 403)) (.fork (.tip 244) (.tip 544)))) (.fork (.fork (.fork (.tip 71) (.tip
    366)) (.fork (.tip 212) (.tip 504))) (.fork (.fork (.tip 141) (.tip 440)) (.fork (.tip 285)
    (.tip 585)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 2) (.tip 592))
    (.tip 292)) (.fork (.tip 147) (.tip 446))) (.fork (.fork (.tip 77) (.tip 374)) (.fork (.tip 218)
    (.tip 510)))) (.fork (.fork (.fork (.tip 38) (.tip 333)) (.fork (.tip 186) (.tip 478))) (.fork
    (.fork (.tip 111) (.tip 411)) (.fork (.tip 251) (.tip 551))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 21) (.tip 612)) (.tip 313)) (.fork (.tip 168) (.tip 462))) (.fork (.fork (.tip 93)
    (.tip 390)) (.fork (.tip 234) (.tip 530)))) (.fork (.fork (.fork (.tip 60) (.tip 353)) (.fork
    (.tip 202) (.tip 494))) (.fork (.fork (.tip 130) (.tip 430)) (.fork (.tip 272) (.tip 572))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 10) (.tip 602)) (.tip 302)) (.fork (.tip 157)
    (.tip 454))) (.fork (.fork (.tip 85) (.tip 382)) (.fork (.tip 226) (.tip 520)))) (.fork (.fork
    (.fork (.tip 49) (.tip 343)) (.fork (.tip 194) (.tip 486))) (.fork (.fork (.tip 119) (.tip 421))
    (.fork (.tip 262) (.tip 561))))) (.fork (.fork (.fork (.fork (.fork (.tip 30) (.tip 622)) (.tip
    323)) (.fork (.tip 178) (.tip 470))) (.fork (.fork (.tip 102) (.tip 400)) (.fork (.tip 242)
    (.tip 541)))) (.fork (.fork (.fork (.tip 69) (.tip 363)) (.fork (.tip 210) (.tip 502))) (.fork
    (.fork (.tip 139) (.tip 438)) (.fork (.tip 282) (.tip 582))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 6) (.tip 597)) (.tip 297)) (.fork (.tip 151) (.tip 450))) (.fork
    (.fork (.tip 81) (.tip 378)) (.fork (.tip 222) (.tip 515)))) (.fork (.fork (.fork (.tip 44)
    (.tip 338)) (.fork (.tip 190) (.tip 482))) (.fork (.fork (.tip 115) (.tip 416)) (.fork (.tip
    257) (.tip 556))))) (.fork (.fork (.fork (.fork (.fork (.tip 26) (.tip 617)) (.tip 318)) (.fork
    (.tip 173) (.tip 466))) (.fork (.fork (.tip 97) (.tip 394)) (.fork (.tip 238) (.tip 536))))
    (.fork (.fork (.fork (.tip 65) (.tip 358)) (.fork (.tip 206) (.tip 498))) (.fork (.fork (.tip
    134) (.tip 434)) (.fork (.tip 277) (.tip 577)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 15) (.tip 607)) (.tip 308)) (.fork (.tip 163) (.tip 458))) (.fork (.fork (.tip 89) (.tip
    386)) (.fork (.tip 230) (.tip 525)))) (.fork (.fork (.fork (.tip 55) (.tip 348)) (.fork (.tip
    198) (.tip 490))) (.fork (.fork (.tip 125) (.tip 426)) (.fork (.tip 267) (.tip 566))))) (.fork
    (.fork (.fork (.fork (.tip 34) (.tip 328)) (.fork (.tip 182) (.tip 474))) (.fork (.fork (.tip
    107) (.tip 406)) (.fork (.tip 246) (.tip 546)))) (.fork (.fork (.fork (.tip 73) (.tip 369))
    (.fork (.tip 214) (.tip 506))) (.fork (.fork (.tip 143) (.tip 442)) (.fork (.tip 287) (.tip
    587))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1) (.tip 591))
    (.tip 291)) (.fork (.tip 146) (.tip 445))) (.fork (.fork (.tip 76) (.tip 373)) (.fork (.tip 217)
    (.tip 509)))) (.fork (.fork (.fork (.tip 37) (.tip 332)) (.fork (.tip 185) (.tip 477))) (.fork
    (.fork (.tip 110) (.tip 410)) (.fork (.tip 250) (.tip 550))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 20) (.tip 611)) (.tip 312)) (.fork (.tip 167) (.tip 461))) (.fork (.fork (.tip 92)
    (.tip 389)) (.fork (.tip 233) (.tip 529)))) (.fork (.fork (.fork (.tip 59) (.tip 352)) (.fork
    (.tip 201) (.tip 493))) (.fork (.fork (.tip 129) (.tip 429)) (.fork (.tip 271) (.tip 571))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip 601)) (.tip 301)) (.fork (.tip 156)
    (.tip 453))) (.fork (.fork (.tip 84) (.tip 381)) (.fork (.tip 225) (.tip 519)))) (.fork (.fork
    (.fork (.tip 48) (.tip 342)) (.fork (.tip 193) (.tip 485))) (.fork (.fork (.tip 118) (.tip 420))
    (.fork (.tip 261) (.tip 560))))) (.fork (.fork (.fork (.fork (.fork (.tip 29) (.tip 621)) (.tip
    322)) (.fork (.tip 177) (.tip 469))) (.fork (.fork (.tip 101) (.tip 399)) (.fork (.tip 241)
    (.tip 540)))) (.fork (.fork (.fork (.tip 68) (.tip 362)) (.fork (.tip 209) (.tip 501))) (.fork
    (.fork (.tip 138) (.tip 437)) (.fork (.tip 281) (.tip 581))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 5) (.tip 596)) (.tip 296)) (.fork (.tip 150) (.tip 449))) (.fork
    (.fork (.tip 80) (.tip 377)) (.fork (.tip 221) (.tip 514)))) (.fork (.fork (.fork (.tip 43)
    (.tip 337)) (.fork (.tip 189) (.tip 481))) (.fork (.fork (.tip 114) (.tip 415)) (.fork (.tip
    256) (.tip 555))))) (.fork (.fork (.fork (.fork (.fork (.tip 25) (.tip 616)) (.tip 317)) (.fork
    (.tip 172) (.tip 465))) (.fork (.fork (.tip 96) (.tip 393)) (.fork (.tip 237) (.tip 535))))
    (.fork (.fork (.fork (.tip 64) (.tip 357)) (.fork (.tip 205) (.tip 497))) (.fork (.fork (.tip
    133) (.tip 433)) (.fork (.tip 276) (.tip 576)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 14) (.tip 606)) (.tip 307)) (.fork (.tip 162) (.tip 457))) (.fork (.fork (.tip 88) (.tip
    385)) (.fork (.tip 229) (.tip 524)))) (.fork (.fork (.fork (.tip 54) (.tip 347)) (.fork (.tip
    197) (.tip 489))) (.fork (.fork (.tip 124) (.tip 425)) (.fork (.tip 266) (.tip 565))))) (.fork
    (.fork (.fork (.fork (.tip 33) (.tip 327)) (.fork (.tip 181) (.tip 473))) (.fork (.fork (.tip
    106) (.tip 405)) (.fork (.tip 245) (.tip 545)))) (.fork (.fork (.fork (.tip 72) (.tip 368))
    (.fork (.tip 213) (.tip 505))) (.fork (.fork (.tip 142) (.tip 441)) (.fork (.tip 286) (.tip
    586)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip 594)) (.tip
    294)) (.fork (.tip 148) (.tip 447))) (.fork (.fork (.tip 78) (.tip 375)) (.fork (.tip 219) (.tip
    511)))) (.fork (.fork (.fork (.tip 40) (.tip 334)) (.fork (.tip 187) (.tip 479))) (.fork (.fork
    (.tip 112) (.tip 412)) (.fork (.tip 253) (.tip 553))))) (.fork (.fork (.fork (.fork (.fork (.tip
    23) (.tip 614)) (.tip 314)) (.fork (.tip 169) (.tip 463))) (.fork (.fork (.tip 94) (.tip 391))
    (.fork (.tip 235) (.tip 532)))) (.fork (.fork (.fork (.tip 61) (.tip 354)) (.fork (.tip 203)
    (.tip 495))) (.fork (.fork (.tip 131) (.tip 431)) (.fork (.tip 274) (.tip 573)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 11) (.tip 604)) (.tip 304)) (.fork (.tip 159) (.tip
    455))) (.fork (.fork (.tip 86) (.tip 383)) (.fork (.tip 227) (.tip 522)))) (.fork (.fork (.fork
    (.tip 51) (.tip 344)) (.fork (.tip 195) (.tip 487))) (.fork (.fork (.tip 121) (.tip 422)) (.fork
    (.tip 264) (.tip 563))))) (.fork (.fork (.fork (.fork (.fork (.tip 31) (.tip 623)) (.tip 324))
    (.fork (.tip 179) (.tip 471))) (.fork (.fork (.tip 104) (.tip 402)) (.fork (.tip 243) (.tip
    543)))) (.fork (.fork (.fork (.tip 70) (.tip 365)) (.fork (.tip 211) (.tip 503))) (.fork (.fork
    (.tip 140) (.tip 439)) (.fork (.tip 284) (.tip 584))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 7) (.tip 599)) (.tip 299)) (.fork (.tip 153) (.tip 451))) (.fork (.fork
    (.tip 82) (.tip 379)) (.fork (.tip 223) (.tip 516)))) (.fork (.fork (.fork (.tip 45) (.tip 339))
    (.fork (.tip 191) (.tip 483))) (.fork (.fork (.tip 116) (.tip 417)) (.fork (.tip 259) (.tip
    558))))) (.fork (.fork (.fork (.fork (.fork (.tip 27) (.tip 619)) (.tip 319)) (.fork (.tip 175)
    (.tip 467))) (.fork (.fork (.tip 98) (.tip 396)) (.fork (.tip 239) (.tip 537)))) (.fork (.fork
    (.fork (.tip 66) (.tip 359)) (.fork (.tip 207) (.tip 499))) (.fork (.fork (.tip 136) (.tip 435))
    (.fork (.tip 279) (.tip 579)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 17) (.tip
    609)) (.tip 309)) (.fork (.tip 164) (.tip 459))) (.fork (.fork (.tip 90) (.tip 387)) (.fork
    (.tip 231) (.tip 527)))) (.fork (.fork (.fork (.tip 56) (.tip 349)) (.fork (.tip 199) (.tip
    491))) (.fork (.fork (.tip 126) (.tip 427)) (.fork (.tip 269) (.tip 568))))) (.fork (.fork
    (.fork (.fork (.tip 35) (.tip 329)) (.fork (.tip 183) (.tip 475))) (.fork (.fork (.tip 108)
    (.tip 407)) (.fork (.tip 247) (.tip 548)))) (.fork (.fork (.fork (.tip 74) (.tip 371)) (.fork
    (.tip 215) (.tip 507))) (.fork (.fork (.tip 144) (.tip 443)) (.fork (.tip 289) (.tip
    589)))))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 0) (.tip 7232)) (.tip 3664)) (.fork (.tip 1793) (.tip 5312))) (.fork (.fork (.fork
    (.tip 848) (.tip 8016)) (.tip 4480)) (.fork (.tip 2688) (.tip 6208)))) (.fork (.fork (.fork
    (.fork (.tip 448) (.tip 7616)) (.tip 4065)) (.fork (.tip 2240) (.tip 5728))) (.fork (.fork
    (.fork (.tip 1360) (.tip 8417)) (.tip 4880)) (.fork (.tip 3200) (.tip 6720))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 225) (.tip 7424)) (.tip 3872)) (.fork (.tip 2032) (.tip 5536)))
    (.fork (.fork (.fork (.tip 1104) (.tip 8224)) (.tip 4673)) (.fork (.tip 2944) (.tip 6464))))
    (.fork (.fork (.fork (.fork (.tip 656) (.tip 7824)) (.tip 4272)) (.fork (.tip 2432) (.tip
    5952))) (.fork (.fork (.tip 1584) (.tip 5072)) (.fork (.tip 3456) (.tip 6976)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 128) (.tip 7328)) (.tip 3760)) (.fork (.tip 1904) (.tip
    5440))) (.fork (.fork (.fork (.tip 976) (.tip 8112)) (.tip 4576)) (.fork (.tip 2816) (.tip
    6336)))) (.fork (.fork (.fork (.fork (.tip 560) (.tip 7713)) (.tip 4176)) (.fork (.tip 2336)
    (.tip 5825))) (.fork (.fork (.fork (.tip 1456) (.tip 8528)) (.tip 4992)) (.fork (.tip 3328)
    (.tip 6848))))) (.fork (.fork (.fork (.fork (.fork (.tip 320) (.tip 7520)) (.tip 3968)) (.fork
    (.tip 2145) (.tip 5632))) (.fork (.fork (.fork (.tip 1232) (.tip 8320)) (.tip 4784)) (.fork
    (.tip 3072) (.tip 6592)))) (.fork (.fork (.fork (.fork (.tip 752) (.tip 7920)) (.tip 4368))
    (.fork (.tip 2560) (.tip 6080))) (.fork (.fork (.tip 1697) (.tip 5184)) (.fork (.tip 3584) (.tip
    7104))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 64) (.tip 7280)) (.tip 3712))
    (.fork (.tip 1856) (.tip 5376))) (.fork (.fork (.fork (.tip 912) (.tip 8064)) (.tip 4528))
    (.fork (.tip 2752) (.tip 6272)))) (.fork (.fork (.fork (.fork (.tip 512) (.tip 7664)) (.tip
    4128)) (.fork (.tip 2288) (.tip 5776))) (.fork (.fork (.fork (.tip 1409) (.tip 8480)) (.tip
    4929)) (.fork (.tip 3264) (.tip 6784))))) (.fork (.fork (.fork (.fork (.fork (.tip 272) (.tip
    7472)) (.tip 3920)) (.fork (.tip 2096) (.tip 5569))) (.fork (.fork (.fork (.tip 1168) (.tip
    8272)) (.tip 4736)) (.fork (.tip 3008) (.tip 6528)))) (.fork (.fork (.fork (.fork (.tip 704)
    (.tip 7872)) (.tip 4320)) (.fork (.tip 2496) (.tip 6016))) (.fork (.fork (.tip 1648) (.tip
    5120)) (.fork (.tip 3520) (.tip 7040)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 192)
    (.tip 7376)) (.tip 3809)) (.fork (.tip 1968) (.tip 5488))) (.fork (.fork (.fork (.tip 1040)
    (.tip 8161)) (.tip 4624)) (.fork (.tip 2880) (.tip 6400)))) (.fork (.fork (.fork (.fork (.tip
    608) (.tip 7776)) (.tip 4224)) (.fork (.tip 2384) (.tip 5888))) (.fork (.fork (.fork (.tip 1520)
    (.tip 8576)) (.tip 5025)) (.fork (.tip 3392) (.tip 6912))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 384) (.tip 7568)) (.tip 4016)) (.fork (.tip 2192) (.tip 5680))) (.fork (.fork (.fork (.tip
    1296) (.tip 8368)) (.tip 4832)) (.fork (.tip 3136) (.tip 6656)))) (.fork (.fork (.fork (.fork
    (.tip 800) (.tip 7968)) (.tip 4417)) (.fork (.tip 2624) (.tip 6144))) (.fork (.fork (.tip 1744)
    (.tip 5248)) (.fork (.tip 3617) (.tip 7168)))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 32) (.tip 7248)) (.tip 3681)) (.fork (.tip 1824) (.tip 5344))) (.fork (.fork
    (.fork (.tip 880) (.tip 8033)) (.tip 4496)) (.fork (.tip 2720) (.tip 6240)))) (.fork (.fork
    (.fork (.fork (.tip 480) (.tip 7648)) (.tip 4096)) (.fork (.tip 2256) (.tip 5760))) (.fork
    (.fork (.fork (.tip 1392) (.tip 8448)) (.tip 4912)) (.fork (.tip 3232) (.tip 6752))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 256) (.tip 7456)) (.tip 3888)) (.fork (.tip 2064) (.tip
    5552))) (.fork (.fork (.fork (.tip 1136) (.tip 8240)) (.tip 4704)) (.fork (.tip 2976) (.tip
    6496)))) (.fork (.fork (.fork (.fork (.tip 673) (.tip 7841)) (.tip 4289)) (.fork (.tip 2464)
    (.tip 5984))) (.fork (.fork (.tip 1616) (.tip 5089)) (.fork (.tip 3488) (.tip 7008)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 160) (.tip 7344)) (.tip 3792)) (.fork (.tip 1936) (.tip
    5472))) (.fork (.fork (.fork (.tip 1008) (.tip 8144)) (.tip 4608)) (.fork (.tip 2848) (.tip
    6368)))) (.fork (.fork (.fork (.fork (.tip 577) (.tip 7744)) (.tip 4193)) (.fork (.tip 2368)
    (.tip 5856))) (.fork (.fork (.fork (.tip 1488) (.tip 8545)) (.tip 5008)) (.fork (.tip 3360)
    (.tip 6880))))) (.fork (.fork (.fork (.fork (.fork (.tip 352) (.tip 7552)) (.tip 4000)) (.fork
    (.tip 2176) (.tip 5648))) (.fork (.fork (.fork (.tip 1264) (.tip 8352)) (.tip 4801)) (.fork
    (.tip 3104) (.tip 6624)))) (.fork (.fork (.fork (.fork (.tip 769) (.tip 7937)) (.tip 4400))
    (.fork (.tip 2592) (.tip 6112))) (.fork (.fork (.tip 1728) (.tip 5216)) (.fork (.tip 3600) (.tip
    7136))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 96) (.tip 7297)) (.tip 3744))
    (.fork (.tip 1888) (.tip 5408))) (.fork (.fork (.fork (.tip 944) (.tip 8096)) (.tip 4545))
    (.fork (.tip 2784) (.tip 6304)))) (.fork (.fork (.fork (.fork (.tip 544) (.tip 7696)) (.tip
    4144)) (.fork (.tip 2305) (.tip 5808))) (.fork (.fork (.fork (.tip 1440) (.tip 8496)) (.tip
    4960)) (.fork (.tip 3296) (.tip 6816))))) (.fork (.fork (.fork (.fork (.fork (.tip 289) (.tip
    7489)) (.tip 3937)) (.fork (.tip 2128) (.tip 5600))) (.fork (.fork (.fork (.tip 1200) (.tip
    8289)) (.tip 4752)) (.fork (.tip 3040) (.tip 6560)))) (.fork (.fork (.fork (.fork (.tip 720)
    (.tip 7904)) (.tip 4352)) (.fork (.tip 2528) (.tip 6048))) (.fork (.fork (.tip 1680) (.tip
    5152)) (.fork (.tip 3552) (.tip 7072)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 208)
    (.tip 7393)) (.tip 3840)) (.fork (.tip 2000) (.tip 5505))) (.fork (.fork (.fork (.tip 1072)
    (.tip 8192)) (.tip 4656)) (.fork (.tip 2912) (.tip 6432)))) (.fork (.fork (.fork (.fork (.tip
    640) (.tip 7792)) (.tip 4256)) (.fork (.tip 2401) (.tip 5920))) (.fork (.fork (.fork (.tip 1552)
    (.tip 8608)) (.tip 5056)) (.fork (.tip 3424) (.tip 6944))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 416) (.tip 7585)) (.tip 4048)) (.fork (.tip 2209) (.tip 5697))) (.fork (.fork (.fork (.tip
    1328) (.tip 8400)) (.tip 4864)) (.fork (.tip 3168) (.tip 6688)))) (.fork (.fork (.fork (.fork
    (.tip 832) (.tip 8000)) (.tip 4448)) (.fork (.tip 2656) (.tip 6176))) (.fork (.fork (.tip 1776)
    (.tip 5280)) (.fork (.tip 3648) (.tip 7200))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 16) (.tip 7233)) (.tip 3680)) (.fork (.tip 1808) (.tip 5328))) (.fork
    (.fork (.fork (.tip 864) (.tip 8032)) (.tip 4481)) (.fork (.tip 2704) (.tip 6224)))) (.fork
    (.fork (.fork (.fork (.tip 464) (.tip 7632)) (.tip 4080)) (.fork (.tip 2241) (.tip 5744)))
    (.fork (.fork (.fork (.tip 1376) (.tip 8432)) (.tip 4896)) (.fork (.tip 3216) (.tip 6736)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 240) (.tip 7440)) (.tip 3873)) (.fork (.tip 2048) (.tip
    5537))) (.fork (.fork (.fork (.tip 1120) (.tip 8225)) (.tip 4688)) (.fork (.tip 2960) (.tip
    6480)))) (.fork (.fork (.fork (.fork (.tip 672) (.tip 7840)) (.tip 4288)) (.fork (.tip 2448)
    (.tip 5968))) (.fork (.fork (.tip 1600) (.tip 5088)) (.fork (.tip 3472) (.tip 6992)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 144) (.tip 7329)) (.tip 3776)) (.fork (.tip 1920) (.tip
    5456))) (.fork (.fork (.fork (.tip 992) (.tip 8128)) (.tip 4592)) (.fork (.tip 2832) (.tip
    6352)))) (.fork (.fork (.fork (.fork (.tip 576) (.tip 7728)) (.tip 4192)) (.fork (.tip 2352)
    (.tip 5840))) (.fork (.fork (.fork (.tip 1472) (.tip 8544)) (.tip 4993)) (.fork (.tip 3344)
    (.tip 6864))))) (.fork (.fork (.fork (.fork (.fork (.tip 336) (.tip 7536)) (.tip 3984)) (.fork
    (.tip 2160) (.tip 5633))) (.fork (.fork (.fork (.tip 1248) (.tip 8336)) (.tip 4800)) (.fork
    (.tip 3088) (.tip 6608)))) (.fork (.fork (.fork (.fork (.tip 768) (.tip 7936)) (.tip 4384))
    (.fork (.tip 2576) (.tip 6096))) (.fork (.fork (.tip 1712) (.tip 5200)) (.fork (.tip 3585) (.tip
    7120))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 80) (.tip 7296)) (.tip 3728))
    (.fork (.tip 1872) (.tip 5392))) (.fork (.fork (.fork (.tip 928) (.tip 8080)) (.tip 4544))
    (.fork (.tip 2768) (.tip 6288)))) (.fork (.fork (.fork (.fork (.tip 528) (.tip 7680)) (.tip
    4129)) (.fork (.tip 2304) (.tip 5792))) (.fork (.fork (.fork (.tip 1424) (.tip 8481)) (.tip
    4944)) (.fork (.tip 3280) (.tip 6800))))) (.fork (.fork (.fork (.fork (.fork (.tip 288) (.tip
    7488)) (.tip 3936)) (.fork (.tip 2112) (.tip 5584))) (.fork (.fork (.fork (.tip 1184) (.tip
    8288)) (.tip 4737)) (.fork (.tip 3024) (.tip 6544)))) (.fork (.fork (.fork (.fork (.tip 705)
    (.tip 7888)) (.tip 4336)) (.fork (.tip 2512) (.tip 6032))) (.fork (.fork (.tip 1664) (.tip
    5136)) (.fork (.tip 3536) (.tip 7056)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 193)
    (.tip 7392)) (.tip 3824)) (.fork (.tip 1984) (.tip 5504))) (.fork (.fork (.fork (.tip 1056)
    (.tip 8176)) (.tip 4640)) (.fork (.tip 2896) (.tip 6416)))) (.fork (.fork (.fork (.fork (.tip
    624) (.tip 7777)) (.tip 4240)) (.fork (.tip 2400) (.tip 5904))) (.fork (.fork (.fork (.tip 1536)
    (.tip 8592)) (.tip 5040)) (.fork (.tip 3408) (.tip 6928))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 400) (.tip 7584)) (.tip 4032)) (.fork (.tip 2208) (.tip 5696))) (.fork (.fork (.fork (.tip
    1312) (.tip 8384)) (.tip 4848)) (.fork (.tip 3152) (.tip 6672)))) (.fork (.fork (.fork (.fork
    (.tip 816) (.tip 7984)) (.tip 4432)) (.fork (.tip 2640) (.tip 6160))) (.fork (.fork (.tip 1760)
    (.tip 5264)) (.fork (.tip 3632) (.tip 7184)))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 48) (.tip 7264)) (.tip 3696)) (.fork (.tip 1840) (.tip 5360))) (.fork (.fork
    (.fork (.tip 896) (.tip 8048)) (.tip 4512)) (.fork (.tip 2736) (.tip 6256)))) (.fork (.fork
    (.fork (.fork (.tip 496) (.tip 7649)) (.tip 4112)) (.fork (.tip 2272) (.tip 5761))) (.fork
    (.fork (.fork (.tip 1408) (.tip 8464)) (.tip 4928)) (.fork (.tip 3248) (.tip 6768))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 257) (.tip 7457)) (.tip 3904)) (.fork (.tip 2080) (.tip
    5568))) (.fork (.fork (.fork (.tip 1152) (.tip 8256)) (.tip 4720)) (.fork (.tip 2992) (.tip
    6512)))) (.fork (.fork (.fork (.fork (.tip 688) (.tip 7856)) (.tip 4304)) (.fork (.tip 2480)
    (.tip 6000))) (.fork (.fork (.tip 1632) (.tip 5104)) (.fork (.tip 3504) (.tip 7024)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 176) (.tip 7360)) (.tip 3808)) (.fork (.tip 1952) (.tip
    5473))) (.fork (.fork (.fork (.tip 1024) (.tip 8160)) (.tip 4609)) (.fork (.tip 2864) (.tip
    6384)))) (.fork (.fork (.fork (.fork (.tip 592) (.tip 7760)) (.tip 4208)) (.fork (.tip 2369)
    (.tip 5872))) (.fork (.fork (.fork (.tip 1504) (.tip 8560)) (.tip 5024)) (.fork (.tip 3376)
    (.tip 6896))))) (.fork (.fork (.fork (.fork (.fork (.tip 368) (.tip 7553)) (.tip 4001)) (.fork
    (.tip 2177) (.tip 5664))) (.fork (.fork (.fork (.tip 1280) (.tip 8353)) (.tip 4816)) (.fork
    (.tip 3120) (.tip 6640)))) (.fork (.fork (.fork (.fork (.tip 784) (.tip 7952)) (.tip 4416))
    (.fork (.tip 2608) (.tip 6128))) (.fork (.fork (.tip 1729) (.tip 5232)) (.fork (.tip 3616) (.tip
    7152))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 112) (.tip 7312)) (.tip
    3745)) (.fork (.tip 1889) (.tip 5424))) (.fork (.fork (.fork (.tip 960) (.tip 8097)) (.tip
    4560)) (.fork (.tip 2800) (.tip 6320)))) (.fork (.fork (.fork (.fork (.tip 545) (.tip 7712))
    (.tip 4160)) (.fork (.tip 2320) (.tip 5824))) (.fork (.fork (.fork (.tip 1441) (.tip 8512))
    (.tip 4976)) (.fork (.tip 3312) (.tip 6832))))) (.fork (.fork (.fork (.fork (.fork (.tip 304)
    (.tip 7504)) (.tip 3952)) (.fork (.tip 2144) (.tip 5616))) (.fork (.fork (.fork (.tip 1216)
    (.tip 8304)) (.tip 4768)) (.fork (.tip 3056) (.tip 6576)))) (.fork (.fork (.fork (.fork (.tip
    736) (.tip 7905)) (.tip 4353)) (.fork (.tip 2544) (.tip 6064))) (.fork (.fork (.tip 1696) (.tip
    5168)) (.fork (.tip 3568) (.tip 7088)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 224)
    (.tip 7408)) (.tip 3856)) (.fork (.tip 2016) (.tip 5520))) (.fork (.fork (.fork (.tip 1088)
    (.tip 8208)) (.tip 4672)) (.fork (.tip 2928) (.tip 6448)))) (.fork (.fork (.fork (.fork (.tip
    641) (.tip 7808)) (.tip 4257)) (.fork (.tip 2416) (.tip 5936))) (.fork (.fork (.fork (.tip 1568)
    (.tip 8624)) (.tip 5057)) (.fork (.tip 3440) (.tip 6960))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 432) (.tip 7600)) (.tip 4064)) (.fork (.tip 2224) (.tip 5712))) (.fork (.fork (.fork (.tip
    1344) (.tip 8416)) (.tip 4865)) (.fork (.tip 3184) (.tip 6704)))) (.fork (.fork (.fork (.fork
    (.tip 833) (.tip 8001)) (.tip 4464)) (.fork (.tip 2672) (.tip 6192))) (.fork (.fork (.tip 1792)
    (.tip 5296)) (.fork (.tip 3649) (.tip 7216)))))))))) σ)
  numSlots := 624
  kept := Store.get step15Kept
  numPivots := 168
  pivot := Store.get step15Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 0) (.tip 322)) (.tip 221)) (.fork (.tip 347) (.tip 540))) (.fork (.fork (.fork
    (.tip 72) (.tip 200)) (.tip 73)) (.fork (.tip 294) (.tip 232)))) (.fork (.fork (.fork (.fork
    (.tip 130) (.tip 196)) (.tip 257)) (.fork (.tip 244) (.tip 430))) (.fork (.fork (.fork (.tip
    150) (.tip 338)) (.tip 80)) (.fork (.tip 352) (.tip 705))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 26) (.tip 795)) (.tip 301)) (.fork (.tip 222) (.tip 457))) (.fork (.fork (.fork (.tip 117)
    (.tip 166)) (.tip 185)) (.fork (.tip 333) (.tip 37)))) (.fork (.fork (.fork (.fork (.tip 368)
    (.tip 816)) (.tip 356)) (.fork (.tip 252) (.tip 406))) (.fork (.fork (.tip 180) (.tip 11))
    (.fork (.tip 411) (.tip 744)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 88) (.tip
    466)) (.tip 224)) (.fork (.tip 65) (.tip 154))) (.fork (.fork (.fork (.tip 96) (.tip 834)) (.tip
    226)) (.fork (.tip 315) (.tip 657)))) (.fork (.fork (.fork (.fork (.tip 341) (.tip 437)) (.tip
    453)) (.fork (.tip 243) (.tip 455))) (.fork (.fork (.fork (.tip 443) (.tip 855)) (.tip 82))
    (.fork (.tip 393) (.tip 475))))) (.fork (.fork (.fork (.fork (.fork (.tip 24) (.tip 388)) (.tip
    253)) (.fork (.tip 29) (.tip 385))) (.fork (.fork (.fork (.tip 132) (.tip 415)) (.tip 492))
    (.fork (.tip 351) (.tip 317)))) (.fork (.fork (.fork (.fork (.tip 63) (.tip 365)) (.tip 468))
    (.fork (.tip 270) (.tip 624))) (.fork (.fork (.tip 299) (.tip 516)) (.fork (.tip 106) (.tip
    768))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 25) (.tip 789)) (.tip 70))
    (.fork (.tip 239) (.tip 549))) (.fork (.fork (.fork (.tip 84) (.tip 828)) (.tip 480)) (.fork
    (.tip 303) (.tip 121)))) (.fork (.fork (.fork (.fork (.tip 48) (.tip 326)) (.tip 448)) (.fork
    (.tip 237) (.tip 582))) (.fork (.fork (.fork (.tip 353) (.tip 22)) (.tip 152)) (.fork (.tip 381)
    (.tip 714))))) (.fork (.fork (.fork (.fork (.fork (.tip 212) (.tip 801)) (.tip 435)) (.fork
    (.tip 228) (.tip 320))) (.fork (.fork (.fork (.tip 126) (.tip 843)) (.tip 259)) (.fork (.tip 13)
    (.tip 263)))) (.fork (.fork (.fork (.fork (.tip 499) (.tip 819)) (.tip 462)) (.fork (.tip 349)
    (.tip 612))) (.fork (.fork (.tip 189) (.tip 504)) (.fork (.tip 103) (.tip 756)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 43) (.tip 792)) (.tip 140)) (.fork (.tip 216) (.tip
    561))) (.fork (.fork (.fork (.tip 105) (.tip 194)) (.tip 146)) (.fork (.tip 100) (.tip 666))))
    (.fork (.fork (.fork (.fork (.tip 133) (.tip 469)) (.tip 456)) (.fork (.tip 249) (.tip 594)))
    (.fork (.fork (.fork (.tip 168) (.tip 494)) (.tip 101)) (.fork (.tip 295) (.tip 732))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 175) (.tip 272)) (.tip 446)) (.fork (.tip 281) (.tip 573)))
    (.fork (.fork (.fork (.tip 141) (.tip 203)) (.tip 382)) (.fork (.tip 363) (.tip 46)))) (.fork
    (.fork (.fork (.fork (.tip 66) (.tip 331)) (.tip 62)) (.fork (.tip 282) (.tip 319))) (.fork
    (.fork (.tip 278) (.tip 528)) (.fork (.tip 158) (.tip 412)))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 7) (.tip 323)) (.tip 191)) (.fork (.tip 449) (.tip 451)))
    (.fork (.fork (.fork (.tip 78) (.tip 38)) (.tip 74)) (.fork (.tip 374) (.tip 193)))) (.fork
    (.fork (.fork (.fork (.tip 241) (.tip 325)) (.tip 310)) (.fork (.tip 245) (.tip 484))) (.fork
    (.fork (.fork (.tip 156) (.tip 169)) (.tip 498)) (.fork (.tip 289) (.tip 409))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 211) (.tip 493)) (.tip 302)) (.fork (.tip 225) (.tip 458))) (.fork
    (.fork (.fork (.tip 123) (.tip 167)) (.tip 313)) (.fork (.tip 339) (.tip 358)))) (.fork (.fork
    (.fork (.fork (.tip 350) (.tip 395)) (.tip 95)) (.fork (.tip 258) (.tip 606))) (.fork (.fork
    (.tip 186) (.tip 14)) (.fork (.tip 298) (.tip 750)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 18) (.tip 467)) (.tip 429)) (.fork (.tip 210) (.tip 262))) (.fork (.fork (.fork
    (.tip 102) (.tip 837)) (.tip 145)) (.fork (.tip 321) (.tip 160)))) (.fork (.fork (.fork (.fork
    (.tip 176) (.tip 328)) (.tip 422)) (.fork (.tip 283) (.tip 157))) (.fork (.fork (.fork (.tip
    162) (.tip 209)) (.tip 83)) (.fork (.tip 292) (.tip 433))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 49) (.tip 271)) (.tip 445)) (.fork (.tip 280) (.tip 567))) (.fork (.fork (.fork (.tip 138)
    (.tip 202)) (.tip 230)) (.fork (.tip 357) (.tip 460)))) (.fork (.fork (.fork (.fork (.tip 131)
    (.tip 47)) (.tip 474)) (.fork (.tip 276) (.tip 190))) (.fork (.fork (.tip 277) (.tip 522))
    (.fork (.tip 107) (.tip 774))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 127)
    (.tip 410)) (.tip 223)) (.fork (.tip 64) (.tip 454))) (.fork (.fork (.fork (.tip 90) (.tip 124))
    (.tip 116)) (.fork (.tip 309) (.tip 651)))) (.fork (.fork (.fork (.fork (.tip 340) (.tip 810))
    (.tip 447)) (.fork (.tip 377) (.tip 588))) (.fork (.fork (.fork (.tip 442) (.tip 23)) (.tip
    118)) (.fork (.tip 387) (.tip 720))))) (.fork (.fork (.fork (.fork (.fork (.tip 89) (.tip 461))
    (.tip 305)) (.fork (.tip 234) (.tip 268))) (.fork (.fork (.fork (.tip 129) (.tip 335)) (.tip
    260)) (.fork (.tip 284) (.tip 386)))) (.fork (.fork (.fork (.fork (.tip 500) (.tip 364)) (.tip
    418)) (.fork (.tip 286) (.tip 618))) (.fork (.fork (.tip 195) (.tip 510)) (.fork (.tip 31) (.tip
    762)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 44) (.tip 362)) (.tip 247)) (.fork
    (.tip 219) (.tip 359))) (.fork (.fork (.fork (.tip 111) (.tip 235)) (.tip 486)) (.fork (.tip
    181) (.tip 672)))) (.fork (.fork (.fork (.fork (.tip 367) (.tip 470)) (.tip 355)) (.fork (.tip
    296) (.tip 187))) (.fork (.fork (.fork (.tip 174) (.tip 125)) (.tip 10)) (.fork (.tip 405) (.tip
    738))))) (.fork (.fork (.fork (.fork (.fork (.tip 36) (.tip 122)) (.tip 441)) (.fork (.tip 179)
    (.tip 452))) (.fork (.fork (.fork (.tip 144) (.tip 849)) (.tip 79)) (.fork (.tip 369) (.tip
    699)))) (.fork (.fork (.fork (.fork (.tip 373) (.tip 199)) (.tip 112)) (.fork (.tip 288) (.tip
    636))) (.fork (.fork (.tip 198) (.tip 534)) (.fork (.tip 220) (.tip 163))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip 164)) (.tip 67)) (.fork (.tip
    201) (.tip 543))) (.fork (.fork (.fork (.tip 75) (.tip 4)) (.tip 113)) (.fork (.tip 297) (.tip
    642)))) (.fork (.fork (.fork (.fork (.tip 42) (.tip 807)) (.tip 308)) (.fork (.tip 215) (.tip
    579))) (.fork (.fork (.fork (.tip 153) (.tip 206)) (.tip 151)) (.fork (.tip 375) (.tip 708)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 92) (.tip 798)) (.tip 248)) (.fork (.tip 178) (.tip
    407))) (.fork (.fork (.fork (.tip 120) (.tip 236)) (.tip 53)) (.fork (.tip 336) (.tip 678))))
    (.fork (.fork (.fork (.fork (.tip 478) (.tip 397)) (.tip 142)) (.fork (.tip 255) (.tip 603)))
    (.fork (.fork (.tip 183) (.tip 1)) (.fork (.tip 414) (.tip 747)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 15) (.tip 476)) (.tip 139)) (.fork (.tip 419) (.tip 558))) (.fork (.fork
    (.fork (.tip 99) (.tip 485)) (.tip 483)) (.fork (.tip 318) (.tip 660)))) (.fork (.fork (.fork
    (.fork (.tip 343) (.tip 392)) (.tip 427)) (.fork (.tip 246) (.tip 488))) (.fork (.fork (.fork
    (.tip 159) (.tip 58)) (.tip 119)) (.fork (.tip 396) (.tip 726))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 27) (.tip 804)) (.tip 438)) (.fork (.tip 98) (.tip 269))) (.fork (.fork (.fork
    (.tip 135) (.tip 846)) (.tip 148)) (.fork (.tip 354) (.tip 690)))) (.fork (.fork (.fork (.fork
    (.tip 370) (.tip 40)) (.tip 471)) (.fork (.tip 273) (.tip 627))) (.fork (.fork (.tip 503) (.tip
    519)) (.fork (.tip 32) (.tip 771))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    9) (.tip 463)) (.tip 426)) (.fork (.tip 207) (.tip 552))) (.fork (.fork (.fork (.tip 87) (.tip
    831)) (.tip 76)) (.fork (.tip 306) (.tip 648)))) (.fork (.fork (.fork (.fork (.tip 51) (.tip
    436)) (.tip 311)) (.fork (.tip 379) (.tip 585))) (.fork (.fork (.fork (.tip 482) (.tip 170))
    (.tip 20)) (.fork (.tip 384) (.tip 717))))) (.fork (.fork (.fork (.fork (.fork (.tip 172) (.tip
    496)) (.tip 250)) (.fork (.tip 231) (.tip 266))) (.fork (.fork (.fork (.tip 439) (.tip 274))
    (.tip 314)) (.fork (.tip 345) (.tip 684)))) (.fork (.fork (.fork (.fork (.tip 287) (.tip 822))
    (.tip 465)) (.fork (.tip 264) (.tip 615))) (.fork (.fork (.tip 192) (.tip 507)) (.fork (.tip
    420) (.tip 759)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 8) (.tip 490)) (.tip 110))
    (.fork (.tip 28) (.tip 403))) (.fork (.fork (.fork (.tip 108) (.tip 56)) (.tip 184)) (.fork
    (.tip 327) (.tip 669)))) (.fork (.fork (.fork (.fork (.tip 57) (.tip 329)) (.tip 459)) (.fork
    (.tip 424) (.tip 597))) (.fork (.fork (.fork (.tip 171) (.tip 858)) (.tip 35)) (.fork (.tip 402)
    (.tip 735))))) (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip 85)) (.tip 256)) (.fork (.tip
    400) (.tip 316))) (.fork (.fork (.fork (.tip 61) (.tip 337)) (.tip 495)) (.fork (.tip 366) (.tip
    696)))) (.fork (.fork (.fork (.fork (.tip 69) (.tip 825)) (.tip 17)) (.fork (.tip 285) (.tip
    633))) (.fork (.fork (.tip 346) (.tip 531)) (.fork (.tip 218) (.tip 780)))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip 786)) (.tip 68)) (.fork (.tip 204)
    (.tip 546))) (.fork (.fork (.fork (.tip 81) (.tip 5)) (.tip 115)) (.fork (.tip 300) (.tip
    645)))) (.fork (.fork (.fork (.fork (.tip 45) (.tip 197)) (.tip 444)) (.fork (.tip 376) (.tip
    431))) (.fork (.fork (.fork (.tip 481) (.tip 852)) (.tip 19)) (.fork (.tip 378) (.tip 711)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 128) (.tip 434)) (.tip 304)) (.fork (.tip 214) (.tip
    265))) (.fork (.fork (.fork (.tip 421) (.tip 334)) (.tip 489)) (.fork (.tip 342) (.tip 681))))
    (.fork (.fork (.fork (.fork (.tip 479) (.tip 398)) (.tip 143)) (.fork (.tip 261) (.tip 609)))
    (.fork (.fork (.tip 380) (.tip 2)) (.fork (.tip 417) (.tip 753)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 21) (.tip 361)) (.tip 109)) (.fork (.tip 213) (.tip 155))) (.fork (.fork
    (.fork (.tip 344) (.tip 55)) (.tip 227)) (.fork (.tip 324) (.tip 663)))) (.fork (.fork (.fork
    (.fork (.tip 54) (.tip 813)) (.tip 428)) (.fork (.tip 293) (.tip 591))) (.fork (.fork (.fork
    (.tip 165) (.tip 59)) (.tip 34)) (.fork (.tip 399) (.tip 729))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 30) (.tip 389)) (.tip 254)) (.fork (.tip 137) (.tip 570))) (.fork (.fork (.fork
    (.tip 472) (.tip 416)) (.tip 149)) (.fork (.tip 360) (.tip 693)))) (.fork (.fork (.fork (.fork
    (.tip 371) (.tip 41)) (.tip 16)) (.fork (.tip 279) (.tip 630))) (.fork (.fork (.tip 104) (.tip
    525)) (.fork (.tip 217) (.tip 777))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    12) (.tip 464)) (.tip 71)) (.fork (.tip 161) (.tip 555))) (.fork (.fork (.fork (.tip 93) (.tip
    233)) (.tip 77)) (.fork (.tip 312) (.tip 654)))) (.fork (.fork (.fork (.fork (.tip 50) (.tip
    391)) (.tip 450)) (.fork (.tip 240) (.tip 487))) (.fork (.fork (.fork (.tip 290) (.tip 208))
    (.tip 501)) (.fork (.tip 390) (.tip 723))))) (.fork (.fork (.fork (.fork (.fork (.tip 173) (.tip
    497)) (.tip 251)) (.fork (.tip 97) (.tip 564))) (.fork (.fork (.fork (.tip 94) (.tip 275)) (.tip
    229)) (.fork (.tip 348) (.tip 687)))) (.fork (.fork (.fork (.fork (.tip 60) (.tip 413)) (.tip
    473)) (.fork (.tip 267) (.tip 621))) (.fork (.fork (.tip 502) (.tip 513)) (.fork (.tip 423)
    (.tip 765)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 91) (.tip 491)) (.tip 432))
    (.fork (.tip 136) (.tip 404))) (.fork (.fork (.fork (.tip 114) (.tip 840)) (.tip 52)) (.fork
    (.tip 330) (.tip 675)))) (.fork (.fork (.fork (.fork (.tip 134) (.tip 394)) (.tip 440)) (.fork
    (.tip 425) (.tip 600))) (.fork (.fork (.fork (.tip 177) (.tip 861)) (.tip 182)) (.fork (.tip
    408) (.tip 741))))) (.fork (.fork (.fork (.fork (.fork (.tip 39) (.tip 86)) (.tip 307)) (.fork
    (.tip 401) (.tip 576))) (.fork (.fork (.fork (.tip 147) (.tip 205)) (.tip 383)) (.fork (.tip
    372) (.tip 702)))) (.fork (.fork (.fork (.fork (.tip 242) (.tip 332)) (.tip 477)) (.fork (.tip
    291) (.tip 639))) (.fork (.fork (.tip 238) (.tip 537)) (.fork (.tip 188) (.tip 783)))))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x93f20f1f3a9cdaf2acc7211318010])) (.tip ([0x93f20f1f3a84db32abc746129c010])))
    (.tip ([0x93f20f1f3abcdb32a9c7461284010]))) (.fork (.tip ([0x93f20f273accdc62abc721127c010]))
    (.tip ([0x93f20f463abcdb32a7c721129c010])))) (.fork (.fork (.tip
    ([0x93f20f333b18daf2a7c7271284010])) (.tip ([0x93f20f1f3accdaf2b18721129c010]))) (.fork (.tip
    ([0x93f20f1f3b18daf2acc721129c010])) (.tip ([0x93f20f333b18d9f2a9c72112bc010]))))) (.fork (.fork
    (.fork (.tip ([0x93f20f1f3accdaf2a9c7461284010])) (.tip ([0x93f20f213accda72abc71f1318010])))
    (.fork (.tip ([0x93f20f1f3b18db32abc7271284010])) (.tip ([0x93f20f463a7cda12a9c73312bc010]))))
    (.fork (.fork (.tip ([0x93f20f1f3b18db32a9c72f1284010])) (.tip
    ([0x93f20f463abcdb32a8471f129c010]))) (.fork (.tip ([0x93f20f463a84daf2acc71f129c010])) (.tip
    ([0x93f20f1f3b18db32a9c72112bc010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x93f20f273accdaf2b1871f1284010])) (.tip ([0x93f20f1f3b18db32abc721129c010]))) (.tip
    ([0x93f20f463accdaf2a9c71f1284010]))) (.fork (.tip ([0x93f20f463accdaf2a9c71f1284010])) (.tip
    ([0x93f20f463a7cdb32a9c72112bc010])))) (.fork (.fork (.tip ([0x93f20f463accdaf2a7c7271284010]))
    (.tip ([0x93f20f2f3b18db32a7c721129c010]))) (.fork (.tip ([0x93f20f1f3b18daf2a9c72112cc010]))
    (.tip ([0x93f20f1f3b18da12abc733129c010]))))) (.fork (.fork (.fork (.tip
    ([0x93f20f463accda72abc71f1284010])) (.tip ([0x93f20f463accda72abc71f1284010]))) (.fork (.tip
    ([0x93f20f1f3accdc62abc7271284010])) (.tip ([0x93f20f1f3b18db32abc721129c010])))) (.fork (.fork
    (.tip ([0x93f20f463accdaf2a9c71f1284010])) (.tip ([0x93f20f463a7cdaf2acc721129c010]))) (.fork
    (.tip ([0x93f20f1f3accdaf2a9c7211318010])) (.tip ([0x93f20f463accda12a9c71f12bc010])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x93f20f273abcdb32b18721127c010])) (.tip
    ([0x93f20f1f3accdc62abc721129c010]))) (.tip ([0x93f20f1f3b18db32a9c72f1284010]))) (.fork (.tip
    ([0x93f20f273b18db32abc71f1284010])) (.tip ([0x93f20f463a7cdb32abc721129c010])))) (.fork (.fork
    (.tip ([0x93f20f463accdaf2a7c7271284010])) (.tip ([0x93f20f1f3abcdb32b18721129c010]))) (.fork
    (.tip ([0x93f20f463accdaf2a9c721127c010])) (.tip ([0x93f20f213b18db32abc71f129c010]))))) (.fork
    (.fork (.fork (.tip ([0x93f20f463abcdb32a9c71f1284010])) (.tip
    ([0x93f20f463accda72abc71f1284010]))) (.fork (.tip ([0x93f20f1f3b18db32abc7271284010])) (.tip
    ([0x93f20f1f3accdc62abc721129c010])))) (.fork (.fork (.tip ([0x93f20f463a7cda72abc7331284010]))
    (.tip ([0x93f20f2f3b18db32a8471f129c010]))) (.fork (.tip ([0x93f20f1f3a84daf2a9c74612cc010]))
    (.tip ([0x93f20f1f3accdc62a9c72112bc010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x93f20f333b18daf2a9c721127c010])) (.tip ([0x93f20f333b18d9f2abc721129c010]))) (.tip
    ([0x93f20f463a84da72abc71f12cc010]))) (.fork (.tip ([0x93f20f1f3abcdb32a9c7211318010])) (.tip
    ([0x93f20f463a7cdaf2a84733129c010])))) (.fork (.fork (.tip ([0x93f20f463accdaf2a9c71f1284010]))
    (.tip ([0x93f20f333b18daf2a8471f129c010]))) (.fork (.tip ([0x93f20f463a7cda72abc72112cc010]))
    (.tip ([0x93f20f213b18db32abc71f129c010]))))) (.fork (.fork (.fork (.tip
    ([0x93f20f463a7cdaf2acc7271284010])) (.tip ([0x93f20f463a9cdb32abc71f1284010]))) (.fork (.tip
    ([0x93f20f1f3accdc62abc7271284010])) (.tip ([0x93f20f463a7cdb32a9c72112bc010])))) (.fork (.fork
    (.tip ([0x93f20f463accd9f2a9c72f1284010])) (.tip ([0x93f20f1f3accdc62abc721129c010]))) (.fork
    (.tip ([0x93f20f1f3accdaf2a9c7461284010])) (.tip ([0x93f20f1f3b18daf2a84733129c010]))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x93f20f273b18daf2acc721127c010]))
    (.tip ([0x93f20f1f3b18db32abc721129c010]))) (.tip ([0x93f20f1f3accdaf2a9c7461284010]))) (.fork
    (.tip ([0x93f20f1f3a9cdb32abc7461284010])) (.tip ([0x93f20f333b18daf2a7c721129c010])))) (.fork
    (.fork (.tip ([0x93f20f463abcdb32a7c7271284010])) (.tip ([0x93f20f1f3b18daf2acc721129c010])))
    (.fork (.tip ([0x93f20f1f3b18daf2a9c72112cc010])) (.tip ([0x93f20f463a84db32abc71f129c010])))))
    (.fork (.fork (.fork (.tip ([0x93f20f333b18daf2a9c71f1284010])) (.tip
    ([0x93f20f213a9cdb32abc71f1318010]))) (.fork (.tip ([0x93f20f1f3accdc62abc7271284010])) (.tip
    ([0x93f20f463a7cdb32abc721129c010])))) (.fork (.fork (.tip ([0x93f20f1f3accdc62a9c72f1284010]))
    (.tip ([0x93f20f463accdaf2a8471f129c010]))) (.fork (.tip ([0x93f20f213accdaf2b1871f129c010]))
    (.tip ([0x93f20f1f3accda12a9c74612bc010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x93f20f1f3accdaf2a9c7211318010])) (.tip ([0x93f20f1f3b18da12abc733129c010]))) (.tip
    ([0x93f20f2f3accdc62a9c71f1284010]))) (.fork (.tip ([0x93f20f333b18daf2a9c71f1284010])) (.tip
    ([0x93f20f463a7cdb32a9c72112bc010])))) (.fork (.fork (.tip ([0x93f20f1f3b18daf2a9c7331284010]))
    (.tip ([0x93f20f1f3accdaf2a84746129c010]))) (.fork (.tip ([0x93f20f2f3b18db32a9c721127c010]))
    (.tip ([0x93f20f463accda12abc71f129c010]))))) (.fork (.fork (.fork (.tip
    ([0x93f20f333b18da72abc71f1284010])) (.tip ([0x93f20f463accda72abc71f1284010]))) (.fork (.tip
    ([0x93f20f1f3b18db32abc7271284010])) (.tip ([0x93f20f463accd9f2abc721129c010])))) (.fork (.fork
    (.tip ([0x93f20f463accd9f2a9c72f1284010])) (.tip ([0x93f20f463accdaf2a7c721129c010]))) (.fork
    (.tip ([0x93f20f1f3abcdb32a9c7211318010])) (.tip ([0x93f20f213b18db32a9c71f12bc010])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x93f20f463a9cdaf2acc71f1284010])) (.tip
    ([0x93f20f1f3accda12abc746129c010]))) (.tip ([0x93f20f2f3accdc62a9c71f1284010]))) (.fork (.tip
    ([0x93f20f273b18db32abc71f1284010])) (.tip ([0x93f20f463accdaf2a9c721127c010])))) (.fork (.fork
    (.tip ([0x93f20f2f3accdc62a7c7271284010])) (.tip ([0x93f20f1f3accdaf2b18721129c010]))) (.fork
    (.tip ([0x93f20f1f3accdaf2a9c7211318010])) (.tip ([0x93f20f1f3accda12abc746129c010]))))) (.fork
    (.fork (.fork (.tip ([0x93f20f2f3accdc62a9c71f1284010])) (.tip
    ([0x93f20f333b18da72abc71f1284010]))) (.fork (.tip ([0x93f20f1f3b18db32abc7271284010])) (.tip
    ([0x93f20f1f3accdc62abc721129c010])))) (.fork (.fork (.tip ([0x93f20f463a9cdb32abc71f1284010]))
    (.tip ([0x93f20f2f3accdc62a8471f129c010]))) (.fork (.tip ([0x93f20f1f3b18daf2a9c72112cc010]))
    (.tip ([0x93f20f1f3b18da12a9c73312bc010])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x93f20f463accda72abc721127c010])) (.tip ([0x93f20f213b18da72abc71f12cc010]))) (.fork (.tip
    ([0x93f20f2f3b18db32a9c721127c010])) (.tip ([0x93f20f463accd9f2a8472f129c010])))) (.fork (.fork
    (.tip ([0x93f20f1f3b18db32a9c72f1284010])) (.tip ([0x93f20f463abcdb32a8471f129c010]))) (.fork
    (.tip ([0x93f20f463a9cdb32abc721127c010])) (.tip ([0x93f20f1f3a84db32a9c74612bc010]))))) (.fork
    (.fork (.fork (.tip ([0x93f20f463accdaf2a7c7271284010])) (.tip
    ([0x93f20f273accdc62abc71f1284010]))) (.fork (.tip ([0x93f20f1f3accdc62abc7271284010])) (.tip
    ([0x93f20f1f3accdc62a9c72112bc010])))) (.fork (.fork (.tip ([0x93f20f463a9cdb32abc721127c010]))
    (.tip ([0x93f20f1f3b18db32abc721129c010]))) (.fork (.tip ([0x93f20f1f3b18daf2a9c7331284010]))
    (.tip ([0x93f20f1f3b18db32a8472f129c010]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x93f20f463a9cdaf2acc721127c010])) (.tip
    ([0x93f20f463a84db32abc71f129c010]))) (.tip ([0x93f20f463abcdb32a9c71f1284010]))) (.fork (.tip
    ([0x93f20f273b18db32abc721127c010])) (.tip ([0x93f20f1f3b18daf2acc721129c010])))) (.fork (.fork
    (.tip ([0x93f20f1f3abcdb32b187271284010])) (.tip ([0x93f20f463accdaf2a7c721129c010]))) (.fork
    (.tip ([0x93f20f463a7cdaf2acc721129c010])) (.tip ([0x93f20f1f3a84db32abc746129c010]))))) (.fork
    (.fork (.fork (.tip ([0x93f20f463accdaf2a9c71f1284010])) (.tip
    ([0x93f20f1f3a9cdb32abc7211318010]))) (.fork (.tip ([0x93f20f463a7cdb32abc7271284010])) (.tip
    ([0x93f20f1f3b18db32abc721129c010])))) (.fork (.fork (.tip ([0x93f20f1f3accdc62a9c72f1284010]))
    (.tip ([0x93f20f1f3accdaf2a84746129c010]))) (.fork (.tip ([0x93f20f213b18daf2acc71f129c010]))
    (.tip ([0x93f20f213b18db32a9c71f12bc010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x93f20f273abcdb32b1871f1284010])) (.tip ([0x93f20f213b18db32abc71f129c010]))) (.tip
    ([0x93f20f1f3accdc62a9c72f1284010]))) (.fork (.tip ([0x93f20f1f3b18daf2a9c7331284010])) (.tip
    ([0x93f20f463accd9f2a9c72112bc010])))) (.fork (.fork (.tip ([0x93f20f2f3accdc62a7c7271284010]))
    (.tip ([0x93f20f2f3accdc62a7c721129c010]))) (.fork (.tip ([0x93f20f333b18daf2a9c721127c010]))
    (.tip ([0x93f20f333b18da12abc71f129c010]))))) (.fork (.fork (.fork (.tip
    ([0x93f20f1f3b18da72abc7331284010])) (.tip ([0x93f20f1f3accda72abc7461284010]))) (.fork (.tip
    ([0x93f20f463accd9f2abc7271284010])) (.tip ([0x93f20f463a7cdb32abc721129c010])))) (.fork (.fork
    (.tip ([0x93f20f463a7cdb32a9c72f1284010])) (.tip ([0x93f20f1f3accdaf2b18721129c010]))) (.fork
    (.tip ([0x93f20f213accdaf2a9c71f1318010])) (.tip ([0x93f20f1f3b18db32a9c72112bc010])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x93f20f1f3a9cdaf2acc7461284010])) (.tip
    ([0x93f20f213accdc62abc71f129c010]))) (.tip ([0x93f20f2f3b18db32a9c71f1284010]))) (.fork (.tip
    ([0x93f20f273accdc62abc71f1284010])) (.tip ([0x93f20f463a7cdaf2a9c72112cc010])))) (.fork (.fork
    (.tip ([0x93f20f2f3b18db32a7c7271284010])) (.tip ([0x93f20f463abcdb32a7c721129c010]))) (.fork
    (.tip ([0x93f20f463abcdb32a9c721127c010])) (.tip ([0x93f20f213accdc62abc71f129c010]))))) (.fork
    (.fork (.fork (.tip ([0x93f20f2f3b18db32a9c71f1284010])) (.tip
    ([0x93f20f1f3b18da72abc7331284010]))) (.fork (.tip ([0x93f20f333b18d9f2abc7271284010])) (.tip
    ([0x93f20f463accd9f2abc721129c010])))) (.fork (.fork (.tip ([0x93f20f463accda72abc71f1284010]))
    (.tip ([0x93f20f1f3accdc62a8472f129c010]))) (.fork (.tip ([0x93f20f463a84daf2a9c71f12cc010]))
    (.tip ([0x93f20f213accdc62a9c71f12bc010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x93f20f1f3accda72abc7211318010])) (.tip ([0x93f20f333b18d9f2a8472f129c010]))) (.tip
    ([0x93f20f1f3b18da72abc72112cc010]))) (.fork (.tip ([0x93f20f463abcdb32a9c721127c010])) (.tip
    ([0x93f20f463a7cdb32a8472f129c010])))) (.fork (.fork (.tip ([0x93f20f463abcdb32a9c71f1284010]))
    (.tip ([0x93f20f463accdaf2a8471f129c010]))) (.fork (.tip ([0x93f20f463accda72abc721127c010]))
    (.tip ([0x93f20f463a84db32abc71f129c010]))))) (.fork (.fork (.fork (.tip
    ([0x93f20f1f3accdaf2b187271284010])) (.tip ([0x93f20f273b18db32abc71f1284010]))) (.fork (.tip
    ([0x93f20f463accd9f2abc7271284010])) (.tip ([0x93f20f1f3b18db32a9c72112bc010])))) (.fork (.fork
    (.tip ([0x93f20f1f3a9cdb32abc7211318010])) (.tip ([0x93f20f463accd9f2abc721129c010]))) (.fork
    (.tip ([0x93f20f463accdaf2a9c71f1284010])) (.tip ([0x93f20f333b18daf2a8471f129c010]))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x93f20f273accdaf2b18721127c010]))
    (.tip ([0x93f20f213b18db32abc71f129c010]))) (.tip ([0x93f20f463accdaf2a9c71f1284010]))) (.fork
    (.tip ([0x93f20f463a9cdb32abc71f1284010])) (.tip ([0x93f20f2f3b18db32a7c721129c010])))) (.fork
    (.fork (.tip ([0x93f20f1f3accdaf2b187271284010])) (.tip ([0x93f20f333b18daf2a7c721129c010])))
    (.fork (.tip ([0x93f20f463a7cdaf2a9c72112cc010])) (.tip ([0x93f20f1f3b18db32abc721129c010])))))
    (.fork (.fork (.fork (.tip ([0x93f20f1f3abcdb32a9c7461284010])) (.tip
    ([0x93f20f1f3accda72abc7461284010]))) (.fork (.tip ([0x93f20f463accd9f2abc7271284010])) (.tip
    ([0x93f20f1f3b18db32abc721129c010])))) (.fork (.fork (.tip ([0x93f20f463accd9f2a9c72f1284010]))
    (.tip ([0x93f20f1f3b18db32a8472f129c010]))) (.fork (.tip ([0x93f20f213abcdb32b1871f129c010]))
    (.tip ([0x93f20f463accda12a9c71f12bc010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x93f20f463accdaf2a9c721127c010])) (.tip ([0x93f20f333b18da12abc71f129c010]))) (.tip
    ([0x93f20f1f3a84da72abc74612cc010]))) (.fork (.tip ([0x93f20f2f3b18db32a9c71f1284010])) (.tip
    ([0x93f20f1f3b18daf2a84733129c010])))) (.fork (.fork (.tip ([0x93f20f463a7cdaf2a9c7331284010]))
    (.tip ([0x93f20f463accdaf2a8471f129c010]))) (.fork (.tip ([0x93f20f1f3b18da72abc72112cc010]))
    (.tip ([0x93f20f1f3b18db32abc721129c010]))))) (.fork (.fork (.fork (.tip
    ([0x93f20f1f3b18daf2acc7271284010])) (.tip ([0x93f20f1f3a9cdb32abc7461284010]))) (.fork (.tip
    ([0x93f20f1f3accdc62abc7271284010])) (.tip ([0x93f20f1f3b18db32a9c72112bc010])))) (.fork (.fork
    (.tip ([0x93f20f463abcdb32a9c71f1284010])) (.tip ([0x93f20f463a7cdb32abc721129c010]))) (.fork
    (.tip ([0x93f20f213abcdb32a9c71f1318010])) (.tip ([0x93f20f463a84db32a9c71f12bc010])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x93f20f273b18daf2acc71f1284010])) (.tip
    ([0x93f20f463accda12abc71f129c010]))) (.tip ([0x93f20f1f3accdaf2a9c7461284010]))) (.fork (.tip
    ([0x93f20f1f3accdaf2a9c7461284010])) (.tip ([0x93f20f463abcdb32a9c721127c010])))) (.fork (.fork
    (.tip ([0x93f20f1f3accdaf2b187271284010])) (.tip ([0x93f20f463accdaf2a7c721129c010]))) (.fork
    (.tip ([0x93f20f463accdaf2a9c721127c010])) (.tip ([0x93f20f463accda12abc71f129c010]))))) (.fork
    (.fork (.fork (.tip ([0x93f20f1f3accda72abc7461284010])) (.tip
    ([0x93f20f1f3accda72abc7461284010]))) (.fork (.tip ([0x93f20f463a7cdb32abc7271284010])) (.tip
    ([0x93f20f333b18d9f2abc721129c010])))) (.fork (.fork (.tip ([0x93f20f463a7cdaf2a9c7331284010]))
    (.tip ([0x93f20f1f3b18daf2acc721129c010]))) (.fork (.tip ([0x93f20f213b18daf2a9c71f12cc010]))
    (.tip ([0x93f20f333b18da12a9c71f12bc010])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x93f20f333b18da72abc721127c010])) (.tip ([0x93f20f1f3accda72abc7211318010]))) (.fork (.tip
    ([0x93f20f2f3accdc62a9c721127c010])) (.tip ([0x93f20f463a7cda12abc733129c010])))) (.fork (.fork
    (.tip ([0x93f20f463a7cdb32a9c72f1284010])) (.tip ([0x93f20f1f3abcdb32a84746129c010]))) (.fork
    (.tip ([0x93f20f1f3a84daf2acc746129c010])) (.tip ([0x93f20f463a84db32a9c71f12bc010]))))) (.fork
    (.fork (.fork (.tip ([0x93f20f1f3b18daf2acc7271284010])) (.tip
    ([0x93f20f273accdc62abc71f1284010]))) (.fork (.tip ([0x93f20f333b18d9f2a9c72f1284010])) (.tip
    ([0x93f20f463accd9f2a9c72112bc010])))) (.fork (.fork (.tip ([0x93f20f273b18db32abc721127c010]))
    (.tip ([0x93f20f1f3abcdb32b18721129c010]))) (.fork (.tip ([0x93f20f333b18daf2a9c71f1284010]))
    (.tip ([0x93f20f2f3b18db32a8471f129c010])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x483e24f1f3a9cdaf2acc7211318010])) (.tip
    ([0x483e24f1f3a84db32abc746129c010]))) (.tip ([0x483e24f1f3abcdb32a9c7461284010]))) (.fork (.tip
    ([0x483e24f273accdc62abc721127c010])) (.tip ([0x483e24f463abcdb32a7c721129c010])))) (.fork
    (.fork (.tip ([0x483e24f333b18daf2a7c7271284010])) (.tip ([0x483e24f1f3accdaf2b18721129c010])))
    (.fork (.tip ([0x483e24f1f3b18daf2acc721129c010])) (.tip
    ([0x483e24f333b18d9f2a9c72112bc010]))))) (.fork (.fork (.fork (.tip
    ([0x483e24f1f3accdaf2a9c7461284010])) (.tip ([0x483e24f213accda72abc71f1318010]))) (.fork (.tip
    ([0x483e24f1f3b18db32abc7271284010])) (.tip ([0x483e24f463a7cda12a9c73312bc010])))) (.fork
    (.fork (.tip ([0x483e24f1f3b18db32a9c72f1284010])) (.tip ([0x483e24f463abcdb32a8471f129c010])))
    (.fork (.tip ([0x483e24f463a84daf2acc71f129c010])) (.tip
    ([0x483e24f1f3b18db32a9c72112bc010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x483e24f273accdaf2b1871f1284010])) (.tip ([0x483e24f1f3b18db32abc721129c010]))) (.tip
    ([0x483e24f463accdaf2a9c71f1284010]))) (.fork (.tip ([0x483e24f463accdaf2a9c71f1284010])) (.tip
    ([0x483e24f463a7cdb32a9c72112bc010])))) (.fork (.fork (.tip
    ([0x483e24f463accdaf2a7c7271284010])) (.tip ([0x483e24f2f3b18db32a7c721129c010]))) (.fork (.tip
    ([0x483e24f1f3b18daf2a9c72112cc010])) (.tip ([0x483e24f1f3b18da12abc733129c010]))))) (.fork
    (.fork (.fork (.tip ([0x483e24f463accda72abc71f1284010])) (.tip
    ([0x483e24f463accda72abc71f1284010]))) (.fork (.tip ([0x483e24f1f3accdc62abc7271284010])) (.tip
    ([0x483e24f1f3b18db32abc721129c010])))) (.fork (.fork (.tip
    ([0x483e24f463accdaf2a9c71f1284010])) (.tip ([0x483e24f463a7cdaf2acc721129c010]))) (.fork (.tip
    ([0x483e24f1f3accdaf2a9c7211318010])) (.tip ([0x483e24f463accda12a9c71f12bc010]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x483e24f273abcdb32b18721127c010])) (.tip
    ([0x483e24f1f3accdc62abc721129c010]))) (.tip ([0x483e24f1f3b18db32a9c72f1284010]))) (.fork (.tip
    ([0x483e24f273b18db32abc71f1284010])) (.tip ([0x483e24f463a7cdb32abc721129c010])))) (.fork
    (.fork (.tip ([0x483e24f463accdaf2a7c7271284010])) (.tip ([0x483e24f1f3abcdb32b18721129c010])))
    (.fork (.tip ([0x483e24f463accdaf2a9c721127c010])) (.tip
    ([0x483e24f213b18db32abc71f129c010]))))) (.fork (.fork (.fork (.tip
    ([0x483e24f463abcdb32a9c71f1284010])) (.tip ([0x483e24f463accda72abc71f1284010]))) (.fork (.tip
    ([0x483e24f1f3b18db32abc7271284010])) (.tip ([0x483e24f1f3accdc62abc721129c010])))) (.fork
    (.fork (.tip ([0x483e24f463a7cda72abc7331284010])) (.tip ([0x483e24f2f3b18db32a8471f129c010])))
    (.fork (.tip ([0x483e24f1f3a84daf2a9c74612cc010])) (.tip
    ([0x483e24f1f3accdc62a9c72112bc010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x483e24f333b18daf2a9c721127c010])) (.tip ([0x483e24f333b18d9f2abc721129c010]))) (.tip
    ([0x483e24f463a84da72abc71f12cc010]))) (.fork (.tip ([0x483e24f1f3abcdb32a9c7211318010])) (.tip
    ([0x483e24f463a7cdaf2a84733129c010])))) (.fork (.fork (.tip
    ([0x483e24f463accdaf2a9c71f1284010])) (.tip ([0x483e24f333b18daf2a8471f129c010]))) (.fork (.tip
    ([0x483e24f463a7cda72abc72112cc010])) (.tip ([0x483e24f213b18db32abc71f129c010]))))) (.fork
    (.fork (.fork (.tip ([0x483e24f463a7cdaf2acc7271284010])) (.tip
    ([0x483e24f463a9cdb32abc71f1284010]))) (.fork (.tip ([0x483e24f1f3accdc62abc7271284010])) (.tip
    ([0x483e24f463a7cdb32a9c72112bc010])))) (.fork (.fork (.tip
    ([0x483e24f463accd9f2a9c72f1284010])) (.tip ([0x483e24f1f3accdc62abc721129c010]))) (.fork (.tip
    ([0x483e24f1f3accdaf2a9c7461284010])) (.tip ([0x483e24f1f3b18daf2a84733129c010])))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x483e24f273b18daf2acc721127c010])) (.tip
    ([0x483e24f1f3b18db32abc721129c010]))) (.tip ([0x483e24f1f3accdaf2a9c7461284010]))) (.fork (.tip
    ([0x483e24f1f3a9cdb32abc7461284010])) (.tip ([0x483e24f333b18daf2a7c721129c010])))) (.fork
    (.fork (.tip ([0x483e24f463abcdb32a7c7271284010])) (.tip ([0x483e24f1f3b18daf2acc721129c010])))
    (.fork (.tip ([0x483e24f1f3b18daf2a9c72112cc010])) (.tip
    ([0x483e24f463a84db32abc71f129c010]))))) (.fork (.fork (.fork (.tip
    ([0x483e24f333b18daf2a9c71f1284010])) (.tip ([0x483e24f213a9cdb32abc71f1318010]))) (.fork (.tip
    ([0x483e24f1f3accdc62abc7271284010])) (.tip ([0x483e24f463a7cdb32abc721129c010])))) (.fork
    (.fork (.tip ([0x483e24f1f3accdc62a9c72f1284010])) (.tip ([0x483e24f463accdaf2a8471f129c010])))
    (.fork (.tip ([0x483e24f213accdaf2b1871f129c010])) (.tip
    ([0x483e24f1f3accda12a9c74612bc010])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x483e24f1f3accdaf2a9c7211318010])) (.tip ([0x483e24f1f3b18da12abc733129c010]))) (.tip
    ([0x483e24f2f3accdc62a9c71f1284010]))) (.fork (.tip ([0x483e24f333b18daf2a9c71f1284010])) (.tip
    ([0x483e24f463a7cdb32a9c72112bc010])))) (.fork (.fork (.tip
    ([0x483e24f1f3b18daf2a9c7331284010])) (.tip ([0x483e24f1f3accdaf2a84746129c010]))) (.fork (.tip
    ([0x483e24f2f3b18db32a9c721127c010])) (.tip ([0x483e24f463accda12abc71f129c010]))))) (.fork
    (.fork (.fork (.tip ([0x483e24f333b18da72abc71f1284010])) (.tip
    ([0x483e24f463accda72abc71f1284010]))) (.fork (.tip ([0x483e24f1f3b18db32abc7271284010])) (.tip
    ([0x483e24f463accd9f2abc721129c010])))) (.fork (.fork (.tip
    ([0x483e24f463accd9f2a9c72f1284010])) (.tip ([0x483e24f463accdaf2a7c721129c010]))) (.fork (.tip
    ([0x483e24f1f3abcdb32a9c7211318010])) (.tip ([0x483e24f213b18db32a9c71f12bc010]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x483e24f463a9cdaf2acc71f1284010])) (.tip
    ([0x483e24f1f3accda12abc746129c010]))) (.tip ([0x483e24f2f3accdc62a9c71f1284010]))) (.fork (.tip
    ([0x483e24f273b18db32abc71f1284010])) (.tip ([0x483e24f463accdaf2a9c721127c010])))) (.fork
    (.fork (.tip ([0x483e24f2f3accdc62a7c7271284010])) (.tip ([0x483e24f1f3accdaf2b18721129c010])))
    (.fork (.tip ([0x483e24f1f3accdaf2a9c7211318010])) (.tip
    ([0x483e24f1f3accda12abc746129c010]))))) (.fork (.fork (.fork (.tip
    ([0x483e24f2f3accdc62a9c71f1284010])) (.tip ([0x483e24f333b18da72abc71f1284010]))) (.fork (.tip
    ([0x483e24f1f3b18db32abc7271284010])) (.tip ([0x483e24f1f3accdc62abc721129c010])))) (.fork
    (.fork (.tip ([0x483e24f463a9cdb32abc71f1284010])) (.tip ([0x483e24f2f3accdc62a8471f129c010])))
    (.fork (.tip ([0x483e24f1f3b18daf2a9c72112cc010])) (.tip
    ([0x483e24f1f3b18da12a9c73312bc010])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x483e24f463accda72abc721127c010])) (.tip ([0x483e24f213b18da72abc71f12cc010]))) (.fork (.tip
    ([0x483e24f2f3b18db32a9c721127c010])) (.tip ([0x483e24f463accd9f2a8472f129c010])))) (.fork
    (.fork (.tip ([0x483e24f1f3b18db32a9c72f1284010])) (.tip ([0x483e24f463abcdb32a8471f129c010])))
    (.fork (.tip ([0x483e24f463a9cdb32abc721127c010])) (.tip
    ([0x483e24f1f3a84db32a9c74612bc010]))))) (.fork (.fork (.fork (.tip
    ([0x483e24f463accdaf2a7c7271284010])) (.tip ([0x483e24f273accdc62abc71f1284010]))) (.fork (.tip
    ([0x483e24f1f3accdc62abc7271284010])) (.tip ([0x483e24f1f3accdc62a9c72112bc010])))) (.fork
    (.fork (.tip ([0x483e24f463a9cdb32abc721127c010])) (.tip ([0x483e24f1f3b18db32abc721129c010])))
    (.fork (.tip ([0x483e24f1f3b18daf2a9c7331284010])) (.tip
    ([0x483e24f1f3b18db32a8472f129c010]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x483e24f463a9cdaf2acc721127c010])) (.tip ([0x483e24f463a84db32abc71f129c010])))
    (.tip ([0x483e24f463abcdb32a9c71f1284010]))) (.fork (.tip ([0x483e24f273b18db32abc721127c010]))
    (.tip ([0x483e24f1f3b18daf2acc721129c010])))) (.fork (.fork (.tip
    ([0x483e24f1f3abcdb32b187271284010])) (.tip ([0x483e24f463accdaf2a7c721129c010]))) (.fork (.tip
    ([0x483e24f463a7cdaf2acc721129c010])) (.tip ([0x483e24f1f3a84db32abc746129c010]))))) (.fork
    (.fork (.fork (.tip ([0x483e24f463accdaf2a9c71f1284010])) (.tip
    ([0x483e24f1f3a9cdb32abc7211318010]))) (.fork (.tip ([0x483e24f463a7cdb32abc7271284010])) (.tip
    ([0x483e24f1f3b18db32abc721129c010])))) (.fork (.fork (.tip
    ([0x483e24f1f3accdc62a9c72f1284010])) (.tip ([0x483e24f1f3accdaf2a84746129c010]))) (.fork (.tip
    ([0x483e24f213b18daf2acc71f129c010])) (.tip ([0x483e24f213b18db32a9c71f12bc010])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x483e24f273abcdb32b1871f1284010])) (.tip
    ([0x483e24f213b18db32abc71f129c010]))) (.tip ([0x483e24f1f3accdc62a9c72f1284010]))) (.fork (.tip
    ([0x483e24f1f3b18daf2a9c7331284010])) (.tip ([0x483e24f463accd9f2a9c72112bc010])))) (.fork
    (.fork (.tip ([0x483e24f2f3accdc62a7c7271284010])) (.tip ([0x483e24f2f3accdc62a7c721129c010])))
    (.fork (.tip ([0x483e24f333b18daf2a9c721127c010])) (.tip
    ([0x483e24f333b18da12abc71f129c010]))))) (.fork (.fork (.fork (.tip
    ([0x483e24f1f3b18da72abc7331284010])) (.tip ([0x483e24f1f3accda72abc7461284010]))) (.fork (.tip
    ([0x483e24f463accd9f2abc7271284010])) (.tip ([0x483e24f463a7cdb32abc721129c010])))) (.fork
    (.fork (.tip ([0x483e24f463a7cdb32a9c72f1284010])) (.tip ([0x483e24f1f3accdaf2b18721129c010])))
    (.fork (.tip ([0x483e24f213accdaf2a9c71f1318010])) (.tip
    ([0x483e24f1f3b18db32a9c72112bc010]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x483e24f1f3a9cdaf2acc7461284010])) (.tip ([0x483e24f213accdc62abc71f129c010]))) (.tip
    ([0x483e24f2f3b18db32a9c71f1284010]))) (.fork (.tip ([0x483e24f273accdc62abc71f1284010])) (.tip
    ([0x483e24f463a7cdaf2a9c72112cc010])))) (.fork (.fork (.tip
    ([0x483e24f2f3b18db32a7c7271284010])) (.tip ([0x483e24f463abcdb32a7c721129c010]))) (.fork (.tip
    ([0x483e24f463abcdb32a9c721127c010])) (.tip ([0x483e24f213accdc62abc71f129c010]))))) (.fork
    (.fork (.fork (.tip ([0x483e24f2f3b18db32a9c71f1284010])) (.tip
    ([0x483e24f1f3b18da72abc7331284010]))) (.fork (.tip ([0x483e24f333b18d9f2abc7271284010])) (.tip
    ([0x483e24f463accd9f2abc721129c010])))) (.fork (.fork (.tip
    ([0x483e24f463accda72abc71f1284010])) (.tip ([0x483e24f1f3accdc62a8472f129c010]))) (.fork (.tip
    ([0x483e24f463a84daf2a9c71f12cc010])) (.tip ([0x483e24f213accdc62a9c71f12bc010])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x483e24f1f3accda72abc7211318010])) (.tip
    ([0x483e24f333b18d9f2a8472f129c010]))) (.tip ([0x483e24f1f3b18da72abc72112cc010]))) (.fork (.tip
    ([0x483e24f463abcdb32a9c721127c010])) (.tip ([0x483e24f463a7cdb32a8472f129c010])))) (.fork
    (.fork (.tip ([0x483e24f463abcdb32a9c71f1284010])) (.tip ([0x483e24f463accdaf2a8471f129c010])))
    (.fork (.tip ([0x483e24f463accda72abc721127c010])) (.tip
    ([0x483e24f463a84db32abc71f129c010]))))) (.fork (.fork (.fork (.tip
    ([0x483e24f1f3accdaf2b187271284010])) (.tip ([0x483e24f273b18db32abc71f1284010]))) (.fork (.tip
    ([0x483e24f463accd9f2abc7271284010])) (.tip ([0x483e24f1f3b18db32a9c72112bc010])))) (.fork
    (.fork (.tip ([0x483e24f1f3a9cdb32abc7211318010])) (.tip ([0x483e24f463accd9f2abc721129c010])))
    (.fork (.tip ([0x483e24f463accdaf2a9c71f1284010])) (.tip
    ([0x483e24f333b18daf2a8471f129c010])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x483e24f273accdaf2b18721127c010])) (.tip ([0x483e24f213b18db32abc71f129c010]))) (.tip
    ([0x483e24f463accdaf2a9c71f1284010]))) (.fork (.tip ([0x483e24f463a9cdb32abc71f1284010])) (.tip
    ([0x483e24f2f3b18db32a7c721129c010])))) (.fork (.fork (.tip
    ([0x483e24f1f3accdaf2b187271284010])) (.tip ([0x483e24f333b18daf2a7c721129c010]))) (.fork (.tip
    ([0x483e24f463a7cdaf2a9c72112cc010])) (.tip ([0x483e24f1f3b18db32abc721129c010]))))) (.fork
    (.fork (.fork (.tip ([0x483e24f1f3abcdb32a9c7461284010])) (.tip
    ([0x483e24f1f3accda72abc7461284010]))) (.fork (.tip ([0x483e24f463accd9f2abc7271284010])) (.tip
    ([0x483e24f1f3b18db32abc721129c010])))) (.fork (.fork (.tip
    ([0x483e24f463accd9f2a9c72f1284010])) (.tip ([0x483e24f1f3b18db32a8472f129c010]))) (.fork (.tip
    ([0x483e24f213abcdb32b1871f129c010])) (.tip ([0x483e24f463accda12a9c71f12bc010])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x483e24f463accdaf2a9c721127c010])) (.tip
    ([0x483e24f333b18da12abc71f129c010]))) (.tip ([0x483e24f1f3a84da72abc74612cc010]))) (.fork (.tip
    ([0x483e24f2f3b18db32a9c71f1284010])) (.tip ([0x483e24f1f3b18daf2a84733129c010])))) (.fork
    (.fork (.tip ([0x483e24f463a7cdaf2a9c7331284010])) (.tip ([0x483e24f463accdaf2a8471f129c010])))
    (.fork (.tip ([0x483e24f1f3b18da72abc72112cc010])) (.tip
    ([0x483e24f1f3b18db32abc721129c010]))))) (.fork (.fork (.fork (.tip
    ([0x483e24f1f3b18daf2acc7271284010])) (.tip ([0x483e24f1f3a9cdb32abc7461284010]))) (.fork (.tip
    ([0x483e24f1f3accdc62abc7271284010])) (.tip ([0x483e24f1f3b18db32a9c72112bc010])))) (.fork
    (.fork (.tip ([0x483e24f463abcdb32a9c71f1284010])) (.tip ([0x483e24f463a7cdb32abc721129c010])))
    (.fork (.tip ([0x483e24f213abcdb32a9c71f1318010])) (.tip
    ([0x483e24f463a84db32a9c71f12bc010]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x483e24f273b18daf2acc71f1284010])) (.tip ([0x483e24f463accda12abc71f129c010]))) (.tip
    ([0x483e24f1f3accdaf2a9c7461284010]))) (.fork (.tip ([0x483e24f1f3accdaf2a9c7461284010])) (.tip
    ([0x483e24f463abcdb32a9c721127c010])))) (.fork (.fork (.tip
    ([0x483e24f1f3accdaf2b187271284010])) (.tip ([0x483e24f463accdaf2a7c721129c010]))) (.fork (.tip
    ([0x483e24f463accdaf2a9c721127c010])) (.tip ([0x483e24f463accda12abc71f129c010]))))) (.fork
    (.fork (.fork (.tip ([0x483e24f1f3accda72abc7461284010])) (.tip
    ([0x483e24f1f3accda72abc7461284010]))) (.fork (.tip ([0x483e24f463a7cdb32abc7271284010])) (.tip
    ([0x483e24f333b18d9f2abc721129c010])))) (.fork (.fork (.tip
    ([0x483e24f463a7cdaf2a9c7331284010])) (.tip ([0x483e24f1f3b18daf2acc721129c010]))) (.fork (.tip
    ([0x483e24f213b18daf2a9c71f12cc010])) (.tip ([0x483e24f333b18da12a9c71f12bc010])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x483e24f333b18da72abc721127c010])) (.tip
    ([0x483e24f1f3accda72abc7211318010]))) (.fork (.tip ([0x483e24f2f3accdc62a9c721127c010])) (.tip
    ([0x483e24f463a7cda12abc733129c010])))) (.fork (.fork (.tip
    ([0x483e24f463a7cdb32a9c72f1284010])) (.tip ([0x483e24f1f3abcdb32a84746129c010]))) (.fork (.tip
    ([0x483e24f1f3a84daf2acc746129c010])) (.tip ([0x483e24f463a84db32a9c71f12bc010]))))) (.fork
    (.fork (.fork (.tip ([0x483e24f1f3b18daf2acc7271284010])) (.tip
    ([0x483e24f273accdc62abc71f1284010]))) (.fork (.tip ([0x483e24f333b18d9f2a9c72f1284010])) (.tip
    ([0x483e24f463accd9f2a9c72112bc010])))) (.fork (.fork (.tip
    ([0x483e24f273b18db32abc721127c010])) (.tip ([0x483e24f1f3abcdb32b18721129c010]))) (.fork (.tip
    ([0x483e24f333b18daf2a9c71f1284010])) (.tip ([0x483e24f2f3b18db32a8471f129c010]))))))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x483c84ea736bcab31d1800c])) (.tip ([0x483c84eb33718aa71cbc00c]))) (.tip
    ([0x213d20eb336bcaa71d1800c]))) (.fork (.tip ([0x483d18eb3369caaf1c8400c])) (.tip
    ([0x483d18eb336bcaa11c9c00c])))) (.fork (.fork (.tip ([0x273d18eb336bcac81c8400c])) (.tip
    ([0x213d20ec6369caaf1ccc00c]))) (.fork (.tip ([0x483d18eb3369caaf1c8400c])) (.tip
    ([0x483d18eb33684aa71cbc00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x483d18eb336bcaa71c8400c])) (.tip ([0x213d20eb33718aa71cbc00c]))) (.tip
    ([0x213d20eb336bcaa71d1800c]))) (.fork (.tip ([0x483d18eb336bcaa71c8400c])) (.tip
    ([0x483c84ec636ccaaf1c9c00c])))) (.fork (.fork (.tip ([0x273cbceb33718ac81c8400c])) (.tip
    ([0x483c84eaf36ccac61c9c00c]))) (.fork (.tip ([0x273d20eb33718aaf1c8400c])) (.tip
    ([0x483d18eb33684aaf1c9c00c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x483c84eb336bcaa71d1800c])) (.tip ([0x463d20eb33684aaf1c9c00c]))) (.tip
    ([0x213d20ec6369caaf1ccc00c]))) (.fork (.tip ([0x213d20ea736ccaaf1d1800c])) (.tip
    ([0x213d20eb336bcac61c9c00c])))) (.fork (.fork (.tip ([0x483c9ceb336bcac61c8400c])) (.tip
    ([0x483c84eb336bcac61c9c00c]))) (.fork (.tip ([0x273d18ec836ccaaf1c8400c])) (.tip
    ([0x333d18ec83684aa71cbc00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x483cccec6369caaf1c8400c])) (.tip ([0x463d20ea136ccaaf1c9c00c]))) (.tip
    ([0x483cbcec636ccaa71c8400c]))) (.fork (.tip ([0x213cbcec636ccaa71d2000c])) (.tip
    ([0x213d18ec836ccaaf1c9c00c])))) (.fork (.fork (.tip ([0x2f3d18ec836ccaa71c8400c])) (.tip
    ([0x213cbcec636ccac81c9c00c]))) (.fork (.tip ([0x213d18ec836bcab31c9c00c])) (.tip
    ([0x483d18eb33684aaf1c9c00c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x213c9ceb336bcac61d2000c])) (.tip ([0x213cccec63720aa71cbc00c]))) (.tip
    ([0x213d20ec636bcaa71ccc00c]))) (.fork (.tip ([0x2f3d18ec836ccaa71c8400c])) (.tip
    ([0x2f3d20eb33718aa11c9c00c])))) (.fork (.fork (.tip ([0x483c9ceaf36ccac61c8400c])) (.tip
    ([0x333d20ec6369caaf1c8400c]))) (.fork (.tip ([0x273cccec63720aaf1c8400c])) (.tip
    ([0x333d18ec836bcaa11c9c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x483d18eb3369caaf1c8400c])) (.tip ([0x483cccec636bcaa11c9c00c]))) (.tip
    ([0x463d20eaf36ccaa71c8400c]))) (.fork (.tip ([0x483c84eaf36ccaa71d1800c])) (.tip
    ([0x483c84ec636bcab31c9c00c])))) (.fork (.fork (.tip ([0x333d18ec836bcaa71c8400c])) (.tip
    ([0x483c84eb336bcac61c9c00c]))) (.fork (.tip ([0x2f3cccec63720aa71c8400c])) (.tip
    ([0x483c84ec636ccaaf1c9c00c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x483c84eb3369caaf1d1800c])) (.tip ([0x213d20ec636ccaaf1c9c00c]))) (.tip
    ([0x213d18ea736ccaaf1d2000c]))) (.fork (.tip ([0x213c9cec636ccaaf1d2000c])) (.tip
    ([0x483c84eb33718aaf1c9c00c])))) (.fork (.fork (.tip ([0x273cbceb33718ac81c8400c])) (.tip
    ([0x483c84ec636bcab31c9c00c]))) (.fork (.tip ([0x273d18eb33720aaf1c8400c])) (.tip
    ([0x213d18ec836ccaaf1c9c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x273d18ec836bcab31c8400c])) (.tip ([0x213d20ec636ccaaf1c9c00c]))) (.tip
    ([0x483d18eb336bcaa71c8400c]))) (.fork (.tip ([0x483d18ea736ccaaf1c8400c])) (.tip
    ([0x213d18eb336bcaa71d2000c])))) (.fork (.fork (.tip ([0x2f3d20eb33718aa71c8400c])) (.tip
    ([0x463d20eaf36ccaa11c9c00c]))) (.fork (.tip ([0x213d18ec836bcaa71ccc00c])) (.tip
    ([0x483d18ea136ccaa71cbc00c])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x213d18ea736bcab31d2000c])) (.tip ([0x483d18eb33684aa71cbc00c]))) (.tip
    ([0x213d18eb336bcaa71d2000c]))) (.fork (.tip ([0x333d18ec836bcaa71c8400c])) (.tip
    ([0x483cbcec636ccaa11c9c00c])))) (.fork (.fork (.tip ([0x273d20ec636bcab31c8400c])) (.tip
    ([0x213d20ea736ccaaf1d1800c]))) (.fork (.tip ([0x483c9cec636ccaaf1c8400c])) (.tip
    ([0x213d18ec836ccaa71cbc00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x483cccec636bcaa71c8400c])) (.tip ([0x333d20ec63684aa71cbc00c]))) (.tip
    ([0x463d20eb336bcaa71c8400c]))) (.fork (.tip ([0x333d20ec636bcaa71c8400c])) (.tip
    ([0x213d20eaf36ccac61c9c00c])))) (.fork (.fork (.tip ([0x333d20ec636bcaa71c8400c])) (.tip
    ([0x483d18eaf36ccaa11c9c00c]))) (.fork (.tip ([0x273d18eb33720aaf1c8400c])) (.tip
    ([0x213d20eb33718aaf1c9c00c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x213d18eb336bcaa71d2000c])) (.tip ([0x333d20ec63684aaf1c9c00c]))) (.tip
    ([0x213d18ec8369caaf1ccc00c]))) (.fork (.tip ([0x213c9cec636ccaaf1d2000c])) (.tip
    ([0x483d18ea136ccaaf1c9c00c])))) (.fork (.fork (.tip ([0x273d18eb336bcac81c8400c])) (.tip
    ([0x483d18eb336bcaa11c9c00c]))) (.fork (.tip ([0x273d20eb33718aaf1c8400c])) (.tip
    ([0x213d20ec636ccaaf1c9c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x273d20ec636bcab31c8400c])) (.tip ([0x213d20eb33718aaf1c9c00c]))) (.tip
    ([0x483d18eb336bcaa71c8400c]))) (.fork (.tip ([0x483c9cec636ccaaf1c8400c])) (.tip
    ([0x213d18ec836bcaa71ccc00c])))) (.fork (.fork (.tip ([0x2f3d20ec636ccaa71c8400c])) (.tip
    ([0x463d20eb336bcaa11c9c00c]))) (.fork (.tip ([0x213d20ec636bcaa71ccc00c])) (.tip
    ([0x483c84ec636ccaa71cbc00c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x483d18ea736bcab31c8400c])) (.tip ([0x483c84ec636ccaaf1c9c00c]))) (.tip
    ([0x213cbcec636ccaa71d2000c]))) (.fork (.tip ([0x2f3d18eb33720aa71c8400c])) (.tip
    ([0x483d18ea136bcab31c9c00c])))) (.fork (.fork (.tip ([0x483d18eaf36ccaa71c8400c])) (.tip
    ([0x463d20eb3369caaf1c8400c]))) (.fork (.tip ([0x273d20ec636ccaaf1c8400c])) (.tip
    ([0x2f3d18eb33720aa11c9c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x483cccec6369caaf1c8400c])) (.tip ([0x483cccec636bcaa11c9c00c]))) (.tip
    ([0x483d18eb336bcaa71c8400c]))) (.fork (.tip ([0x483d18eaf36ccaa71c8400c])) (.tip
    ([0x213cccec636bcac81c9c00c])))) (.fork (.fork (.tip ([0x2f3d20ec636ccaa71c8400c])) (.tip
    ([0x213d18eb336bcac81c9c00c]))) (.fork (.tip ([0x213d20ec636bcab31c9c00c])) (.tip
    ([0x483d18ea136ccaaf1c9c00c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x213d18eb3369caaf1d2000c])) (.tip ([0x213d20ec636ccaa71cbc00c]))) (.tip
    ([0x463d20ea136bcaa71ccc00c]))) (.fork (.tip ([0x463d20ea736ccaaf1c8400c])) (.tip
    ([0x483d18eb33684aaf1c9c00c])))) (.fork (.fork (.tip ([0x273d20eb336bcac61c8400c])) (.tip
    ([0x483cccec636bcaa11c9c00c]))) (.fork (.tip ([0x273d20eb33718aaf1c8400c])) (.tip
    ([0x483c84eb33718aaf1c9c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x273d20eb336bcac61c8400c])) (.tip ([0x213cccec63720aaf1c9c00c]))) (.tip
    ([0x2f3d20eb33718aa71c8400c]))) (.fork (.tip ([0x483c9ceb33718aaf1c8400c])) (.tip
    ([0x483d18ea136ccaa71cbc00c])))) (.fork (.fork (.tip ([0x2f3d20eb33718aa71c8400c])) (.tip
    ([0x483d18eb336bcaa11c9c00c]))) (.fork (.tip ([0x213d18eaf36ccaa71d2000c])) (.tip
    ([0x483c84ec636ccaa71cbc00c]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x213d20ea736bcab31d1800c])) (.tip ([0x213d20eb33718aa71cbc00c]))) (.tip
    ([0x483d18eb336bcaa71c8400c]))) (.fork (.tip ([0x333d18ec8369caaf1c8400c])) (.tip
    ([0x2f3d20ec636ccaa11c9c00c])))) (.fork (.fork (.tip ([0x483c9cec636bcab31c8400c])) (.tip
    ([0x213d20eb3369caaf1d1800c]))) (.fork (.tip ([0x273d18eb33720aaf1c8400c])) (.tip
    ([0x213d18eb33720aa71cbc00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x463d20eb336bcaa71c8400c])) (.tip ([0x483cccec63684aa71cbc00c]))) (.tip
    ([0x213d20eaf36ccaa71d1800c]))) (.fork (.tip ([0x483cccec636bcaa71c8400c])) (.tip
    ([0x213d20ec636ccaaf1c9c00c])))) (.fork (.fork (.tip ([0x483cccec636bcaa71c8400c])) (.tip
    ([0x213d20eaf36ccac61c9c00c]))) (.fork (.tip ([0x483d18eb3369caaf1c8400c])) (.tip
    ([0x213d18eb33720aaf1c9c00c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x213d20eb336bcaa71d1800c])) (.tip ([0x483cccec63684aaf1c9c00c]))) (.tip
    ([0x483d18ea1369caaf1ccc00c]))) (.fork (.tip ([0x213d18ea736ccaaf1d2000c])) (.tip
    ([0x213d18eb336bcac81c9c00c])))) (.fork (.fork (.tip ([0x273d20eb336bcac61c8400c])) (.tip
    ([0x213d20eb336bcac61c9c00c]))) (.fork (.tip ([0x483c9ceb33718aaf1c8400c])) (.tip
    ([0x483c84ec636ccaaf1c9c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x483c9cec636bcab31c8400c])) (.tip ([0x213d20ec636ccaaf1c9c00c]))) (.tip
    ([0x2f3d20ec636ccaa71c8400c]))) (.fork (.tip ([0x213cbceb33718aa71d2000c])) (.tip
    ([0x483d18ea136bcaa71ccc00c])))) (.fork (.fork (.tip ([0x483cbcec636ccaa71c8400c])) (.tip
    ([0x213cbceb33718ac81c9c00c]))) (.fork (.tip ([0x483c84ec636bcaa71ccc00c])) (.tip
    ([0x213d18eb33720aaf1c9c00c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x213c9ceaf36ccac61d2000c])) (.tip ([0x463d20ea136ccaaf1c9c00c]))) (.tip
    ([0x213cccec636bcaa71d2000c]))) (.fork (.tip ([0x2f3d18eb33720aa71c8400c])) (.tip
    ([0x213d20ec636bcab31c9c00c])))) (.fork (.fork (.tip ([0x273d20eaf36ccac61c8400c])) (.tip
    ([0x463d20eb3369caaf1c8400c]))) (.fork (.tip ([0x483c9cec636ccaaf1c8400c])) (.tip
    ([0x2f3d18ec836ccaa11c9c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x463d20eb3369caaf1c8400c])) (.tip ([0x333d20ec636bcaa11c9c00c]))) (.tip
    ([0x483d18eaf36ccaa71c8400c]))) (.fork (.tip ([0x213d20eaf36ccaa71d1800c])) (.tip
    ([0x213d20ec636bcab31c9c00c])))) (.fork (.fork (.tip ([0x483cbcec636ccaa71c8400c])) (.tip
    ([0x213d20eb336bcac61c9c00c]))) (.fork (.tip ([0x483c84ec636bcab31c9c00c])) (.tip
    ([0x213d20ec636ccaaf1c9c00c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x213d20eb3369caaf1d1800c])) (.tip ([0x463d20ea136ccaa71cbc00c]))) (.tip
    ([0x463d20ea136bcab31c9c00c]))) (.fork (.tip ([0x483d18ea736ccaaf1c8400c])) (.tip
    ([0x213d20eb33718aaf1c9c00c])))) (.fork (.fork (.tip ([0x483c9ceb336bcac61c8400c])) (.tip
    ([0x213d20ec636bcab31c9c00c]))) (.fork (.tip ([0x273d20ec636ccaaf1c8400c])) (.tip
    ([0x213d20ec636ccaaf1c9c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x483c9ceb336bcac61c8400c])) (.tip ([0x333d20ec63684aaf1c9c00c]))) (.tip
    ([0x483cbceb33718aa71c8400c]))) (.fork (.tip ([0x273d18ec836ccaaf1c8400c])) (.tip
    ([0x213d18eaf36ccaa71d2000c])))) (.fork (.fork (.tip ([0x483cbceb33718aa71c8400c])) (.tip
    ([0x483d18eaf36ccaa11c9c00c]))) (.fork (.tip ([0x213d18eb336bcaa71d2000c])) (.tip
    ([0x213d18ec836ccaa71cbc00c])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x213c9cec636bcab31d2000c])) (.tip ([0x213d18eb33720aa71cbc00c]))) (.tip
    ([0x483c84ec636bcaa71ccc00c]))) (.fork (.tip ([0x483d18eb336bcaa71c8400c])) (.tip
    ([0x483cbceb33718aa11c9c00c])))) (.fork (.fork (.tip ([0x273cccec636bcac81c8400c])) (.tip
    ([0x463d20eb3369caaf1c8400c]))) (.fork (.tip ([0x273d20ec636ccaaf1c8400c])) (.tip
    ([0x333d20ec636bcaa11c9c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x463d20eaf36ccaa71c8400c])) (.tip ([0x213d20ec636ccaa71cbc00c]))) (.tip
    ([0x333d20ec636bcaa71c8400c]))) (.fork (.tip ([0x483cccec636bcaa71c8400c])) (.tip
    ([0x213d18eaf36ccac81c9c00c])))) (.fork (.fork (.tip ([0x483d18eb336bcaa71c8400c])) (.tip
    ([0x213d18eaf36ccac81c9c00c]))) (.fork (.tip ([0x273d20eb33718aaf1c8400c])) (.tip
    ([0x213cccec63720aaf1c9c00c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x213cccec636bcaa71d2000c])) (.tip ([0x483cccec63684aaf1c9c00c]))) (.tip
    ([0x213d18eb3369caaf1d2000c]))) (.fork (.tip ([0x213c9ceb33718aaf1d2000c])) (.tip
    ([0x213d18ec836ccaaf1c9c00c])))) (.fork (.fork (.tip ([0x273cbcec636ccac81c8400c])) (.tip
    ([0x213d18eb336bcac81c9c00c]))) (.fork (.tip ([0x483d18eb3369caaf1c8400c])) (.tip
    ([0x483d18ea136ccaaf1c9c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x483d18ea736bcab31c8400c])) (.tip ([0x463d20eb33684aaf1c9c00c]))) (.tip
    ([0x463d20eb336bcaa71c8400c]))) (.fork (.tip ([0x273d20ec636ccaaf1c8400c])) (.tip
    ([0x483d18eb336bcaa71c8400c])))) (.fork (.fork (.tip ([0x483cbceb33718aa71c8400c])) (.tip
    ([0x483d18eb336bcaa11c9c00c]))) (.fork (.tip ([0x483d18ea136bcaa71ccc00c])) (.tip
    ([0x213d20ec636ccaa71cbc00c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x463d20ea736bcab31c8400c])) (.tip ([0x213d20ec636ccaaf1c9c00c]))) (.tip
    ([0x483c84ec6369caaf1ccc00c]))) (.fork (.tip ([0x483c84ea736ccaaf1d1800c])) (.tip
    ([0x213d18ec836bcab31c9c00c])))) (.fork (.fork (.tip ([0x273d18eaf36ccac81c8400c])) (.tip
    ([0x463d20ea736ccaaf1c8400c]))) (.fork (.tip ([0x483d18ea736ccaaf1c8400c])) (.tip
    ([0x333d18ec83684aaf1c9c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x333d20ec6369caaf1c8400c])) (.tip ([0x2f3d20ec636ccaa11c9c00c]))) (.tip
    ([0x463d20eb336bcaa71c8400c]))) (.fork (.tip ([0x213d18eaf36ccaa71d2000c])) (.tip
    ([0x213cbcec636ccac81c9c00c])))) (.fork (.fork (.tip ([0x483d18eaf36ccaa71c8400c])) (.tip
    ([0x483cbcec636ccaa11c9c00c]))) (.fork (.tip ([0x483d18ea136bcab31c9c00c])) (.tip
    ([0x213d18ec836ccaaf1c9c00c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x213cccec6369caaf1d2000c])) (.tip ([0x463d20eb33684aa71cbc00c]))) (.tip
    ([0x213d20ec636bcaa71ccc00c]))) (.fork (.tip ([0x463d20eb336bcaa71c8400c])) (.tip
    ([0x213d18eb33720aaf1c9c00c])))) (.fork (.fork (.tip ([0x273d18eb336bcac81c8400c])) (.tip
    ([0x213cccec636bcac81c9c00c]))) (.fork (.tip ([0x483c9ceb33718aaf1c8400c])) (.tip
    ([0x213d20eb33718aaf1c9c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x483d18eb336bcaa71c8400c])) (.tip ([0x2f3cccec63720aa11c9c00c]))) (.tip
    ([0x463d20ea1369caaf1ccc00c]))) (.fork (.tip ([0x273d20eb33718aaf1c8400c])) (.tip
    ([0x213d18ec836ccaa71cbc00c])))) (.fork (.fork (.tip ([0x2f3d18eb33720aa71c8400c])) (.tip
    ([0x463d20eb336bcaa11c9c00c]))) (.fork (.tip ([0x483c84eb336bcaa71d1800c])) (.tip
    ([0x213d20ec636ccaa71cbc00c])))))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x483c9ceb33718aaf1c8400c])) (.tip ([0x483d18eaf36ccaa11c9c00c]))) (.tip
    ([0x483cbcec636ccaa11c9c00c]))) (.fork (.fork (.tip ([0x483d18ea736ccaaf1c8400c])) (.tip
    ([0x483d18eb336bcaa71c8400c]))) (.tip ([0x483d18eaf36ccaa71c8400c])))) (.fork (.fork (.fork
    (.tip ([0x483d18eb336bcaa71c8400c])) (.tip ([0x483cccec63684aaf1c9c00c]))) (.tip
    ([0x483cccec6369caaf1c8400c]))) (.fork (.tip ([0x483c84eb3369caaf1d1800c])) (.tip
    ([0x483d18eb33684aaf1c9c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x483c9cec636bcab31c8400c])) (.tip ([0x483c84ec636ccaaf1c9c00c]))) (.tip
    ([0x483c84ec636bcab31c9c00c]))) (.fork (.tip ([0x483d18ea136ccaaf1c9c00c])) (.tip
    ([0x483d18eb3369caaf1c8400c])))) (.fork (.fork (.fork (.tip ([0x483d18ea1369caaf1ccc00c])) (.tip
    ([0x483d18eb336bcaa11c9c00c]))) (.tip ([0x483d18eaf36ccaa11c9c00c]))) (.fork (.tip
    ([0x483c84ec636ccaaf1c9c00c])) (.tip ([0x483d18eb33684aaf1c9c00c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x483c9ceb33718aaf1c8400c])) (.tip ([0x483c84eb33718aa71cbc00c]))) (.tip
    ([0x483d18eb33684aaf1c9c00c]))) (.fork (.fork (.tip ([0x483c84ec636bcaa71ccc00c])) (.tip
    ([0x483cccec63684aaf1c9c00c]))) (.tip ([0x483c84eb336bcaa71d1800c])))) (.fork (.fork (.fork
    (.tip ([0x483cbceb33718aa71c8400c])) (.tip ([0x483d18eb336bcaa71c8400c]))) (.tip
    ([0x483d18eb336bcaa71c8400c]))) (.fork (.tip ([0x483c84ec636bcab31c9c00c])) (.tip
    ([0x483cbcec636ccaa71c8400c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x483d18ea136ccaa71cbc00c])) (.tip ([0x483d18eb336bcaa71c8400c]))) (.tip
    ([0x483cccec6369caaf1c8400c]))) (.fork (.tip ([0x483d18eaf36ccaa71c8400c])) (.tip
    ([0x483d18ea136ccaa71cbc00c])))) (.fork (.fork (.fork (.tip ([0x483d18ea136ccaaf1c9c00c])) (.tip
    ([0x483d18eb33684aa71cbc00c]))) (.tip ([0x483d18ea736ccaaf1c8400c]))) (.fork (.tip
    ([0x483c9ceb33718aaf1c8400c])) (.tip ([0x483cccec6369caaf1c8400c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x483d18ea736bcab31c8400c])) (.tip ([0x483c84ec636ccaa71cbc00c])))
    (.tip ([0x483c84ec636ccaa71cbc00c]))) (.fork (.fork (.tip ([0x483d18ea736ccaaf1c8400c])) (.tip
    ([0x483cbceb33718aa11c9c00c]))) (.tip ([0x483cbcec636ccaa71c8400c])))) (.fork (.fork (.fork
    (.tip ([0x483cbcec636ccaa11c9c00c])) (.tip ([0x483cbcec636ccaa71c8400c]))) (.tip
    ([0x483c84eb336bcaa71d1800c]))) (.fork (.tip ([0x483d18eb3369caaf1c8400c])) (.tip
    ([0x483cccec636bcaa71c8400c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x483d18ea136bcab31c9c00c])) (.tip ([0x483c84eb33718aaf1c9c00c]))) (.tip
    ([0x483d18ea136bcaa71ccc00c]))) (.fork (.tip ([0x483c9ceb336bcac61c8400c])) (.tip
    ([0x483d18eaf36ccaa11c9c00c])))) (.fork (.fork (.fork (.tip ([0x483d18eb3369caaf1c8400c])) (.tip
    ([0x483c84ec636ccaaf1c9c00c]))) (.tip ([0x483c84ec636ccaaf1c9c00c]))) (.fork (.tip
    ([0x483cccec636bcaa71c8400c])) (.tip ([0x483d18eaf36ccaa71c8400c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x483d18eb3369caaf1c8400c])) (.tip ([0x483cccec636bcaa11c9c00c]))) (.tip
    ([0x483c9ceb336bcac61c8400c]))) (.fork (.fork (.tip ([0x483c84ec6369caaf1ccc00c])) (.tip
    ([0x483cbceb33718aa71c8400c]))) (.tip ([0x483cccec636bcaa71c8400c])))) (.fork (.fork (.fork
    (.tip ([0x483c84eaf36ccac61c9c00c])) (.tip ([0x483d18eb336bcaa11c9c00c]))) (.tip
    ([0x483d18eb3369caaf1c8400c]))) (.fork (.tip ([0x483d18ea136ccaaf1c9c00c])) (.tip
    ([0x483cbcec636ccaa71c8400c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x483d18ea736bcab31c8400c])) (.tip ([0x483d18eb336bcaa71c8400c]))) (.tip
    ([0x483d18ea136ccaaf1c9c00c]))) (.fork (.tip ([0x483c84ec636bcaa71ccc00c])) (.tip
    ([0x483c84ec636ccaa71cbc00c])))) (.fork (.fork (.fork (.tip ([0x483c9cec636bcab31c8400c])) (.tip
    ([0x483c84eb33718aaf1c9c00c]))) (.tip ([0x483cccec636bcaa71c8400c]))) (.fork (.tip
    ([0x483c84eb336bcac61c9c00c])) (.tip ([0x483d18eb336bcaa71c8400c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x483d18ea136ccaa71cbc00c])) (.tip
    ([0x483c84ec636ccaaf1c9c00c]))) (.tip ([0x483d18ea136ccaa71cbc00c]))) (.fork (.fork (.tip
    ([0x483c9cec636ccaaf1c8400c])) (.tip ([0x483cbcec636ccaa11c9c00c]))) (.tip
    ([0x483cccec636bcaa71c8400c])))) (.fork (.fork (.fork (.tip ([0x483c84ea736ccaaf1d1800c])) (.tip
    ([0x483c84ec636ccaa71cbc00c]))) (.tip ([0x483c9cec636ccaaf1c8400c]))) (.fork (.tip
    ([0x483cccec6369caaf1c8400c])) (.tip ([0x483d18eb336bcaa71c8400c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x483d18ea736ccaaf1c8400c])) (.tip ([0x483cccec63684aa71cbc00c]))) (.tip
    ([0x483c84eb336bcac61c9c00c]))) (.fork (.tip ([0x483cccec636bcaa11c9c00c])) (.tip
    ([0x483d18eb336bcaa11c9c00c])))) (.fork (.fork (.fork (.tip ([0x483c84ec6369caaf1ccc00c])) (.tip
    ([0x483d18eb33684aaf1c9c00c]))) (.tip ([0x483d18eaf36ccaa11c9c00c]))) (.fork (.tip
    ([0x483c9ceaf36ccac61c8400c])) (.tip ([0x483cccec63684aa71cbc00c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x483cbceb33718aa71c8400c])) (.tip ([0x483c9ceb33718aaf1c8400c]))) (.tip
    ([0x483cccec63684aaf1c9c00c]))) (.fork (.fork (.tip ([0x483d18ea1369caaf1ccc00c])) (.tip
    ([0x483d18eb33684aaf1c9c00c]))) (.tip ([0x483c84eaf36ccaa71d1800c])))) (.fork (.fork (.fork
    (.tip ([0x483d18eaf36ccaa71c8400c])) (.tip ([0x483d18eaf36ccaa71c8400c]))) (.tip
    ([0x483cccec636bcaa71c8400c]))) (.fork (.tip ([0x483d18eaf36ccaa71c8400c])) (.tip
    ([0x483d18eb336bcaa71c8400c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x483d18eb33684aa71cbc00c])) (.tip ([0x483cbcec636ccaa71c8400c]))) (.tip
    ([0x483cccec636bcaa11c9c00c]))) (.fork (.tip ([0x483c9cec636ccaaf1c8400c])) (.tip
    ([0x483d18eb33684aa71cbc00c])))) (.fork (.fork (.fork (.tip ([0x483c9ceaf36ccac61c8400c])) (.tip
    ([0x483d18eb336bcaa71c8400c]))) (.tip ([0x483c9cec636ccaaf1c8400c]))) (.fork (.tip
    ([0x483c84ea736ccaaf1d1800c])) (.tip ([0x483d18eb336bcaa71c8400c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x483c9ceb33718aaf1c8400c])) (.tip ([0x483c84eb33718aa71cbc00c])))
    (.tip ([0x483c84eb33718aaf1c9c00c]))) (.fork (.fork (.tip ([0x483d18ea136bcab31c9c00c])) (.tip
    ([0x483d18eb33684aaf1c9c00c]))) (.tip ([0x483d18eb3369caaf1c8400c])))) (.fork (.fork (.fork
    (.tip ([0x483cccec63684aaf1c9c00c])) (.tip ([0x483d18eaf36ccaa71c8400c]))) (.tip
    ([0x483c84eaf36ccaa71d1800c]))) (.fork (.tip ([0x483d18eb336bcaa11c9c00c])) (.tip
    ([0x483d18eb336bcaa71c8400c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x483c9cec636ccaaf1c8400c])) (.tip ([0x483d18eb336bcaa71c8400c]))) (.tip
    ([0x483c84eb3369caaf1d1800c]))) (.fork (.tip ([0x483d18eb3369caaf1c8400c])) (.tip
    ([0x483d18ea136ccaaf1c9c00c])))) (.fork (.fork (.fork (.tip ([0x483d18ea736ccaaf1c8400c])) (.tip
    ([0x483c84eb33718aaf1c9c00c]))) (.tip ([0x483c84ec636ccaaf1c9c00c]))) (.fork (.tip
    ([0x483c9ceb33718aaf1c8400c])) (.tip ([0x483d18eb3369caaf1c8400c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x483c84ec636ccaaf1c9c00c])) (.tip ([0x483d18eb336bcaa11c9c00c]))) (.tip
    ([0x483c9cec636ccaaf1c8400c]))) (.fork (.fork (.tip ([0x483d18ea736ccaaf1c8400c])) (.tip
    ([0x483d18eb3369caaf1c8400c]))) (.tip ([0x483d18eaf36ccaa71c8400c])))) (.fork (.fork (.fork
    (.tip ([0x483d18ea136bcaa71ccc00c])) (.tip ([0x483cbceb33718aa11c9c00c]))) (.tip
    ([0x483d18eb336bcaa11c9c00c]))) (.fork (.tip ([0x483d18ea136ccaaf1c9c00c])) (.tip
    ([0x483cccec636bcaa11c9c00c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x483d18eb33684aa71cbc00c])) (.tip ([0x483cbcec636ccaa11c9c00c]))) (.tip
    ([0x483d18eb336bcaa71c8400c]))) (.fork (.tip ([0x483cbceb33718aa71c8400c])) (.tip
    ([0x483c84ec636ccaaf1c9c00c])))) (.fork (.fork (.fork (.tip ([0x483cbceb33718aa71c8400c])) (.tip
    ([0x483cbcec636ccaa71c8400c]))) (.tip ([0x483cbceb33718aa71c8400c]))) (.fork (.tip
    ([0x483c84eaf36ccac61c9c00c])) (.tip ([0x483d18eb3369caaf1c8400c]))))))))) i)

end KnightMoveScan

end Knot
